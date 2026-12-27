import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1d239c718a7)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xae12423807) (leaf 0xba56d2d8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe8dca252)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd2d9e244)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xfe5f525e)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a27446885) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe214424811) (leaf 0xc4d82302)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xf45e13c0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13e2744d81b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xdd5b3364)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1e2304588a9) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10960b414)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1922a444885) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbed7623a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x5d03a)) (.fork (leaf 0x15a2a452825) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12b8a6)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47b879)) (.fork (leaf 0x16e27c4b817) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xd85a9248)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622bc5588f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x105603262)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x2023c477871)) (.fork (leaf 0x1a626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x121892)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xf95eb3d4)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xe1dbc24e)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xb4561234)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x10de14266)) (leaf 0x400708de1b8360680a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 120 [119, 128, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 20 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 14 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1d239c648a9)) (.fork (leaf 0x12e23c43883) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc571238)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2023e4708c1)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xec5d1254)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x112a23)) (.fork (leaf 0x16e27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd4da2342)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19a31446885)) (.fork (leaf 0x1da2b45588d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x101dfc260)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x340580a012223044010) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x120890)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22c454889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xf75e725a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xdfdb824c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb155b2b4)) (.fork (leaf 0x1762d459833) (leaf 0x63e))) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1338b6)) (leaf 0x2023846e861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 17 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(finish h)⟩⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15626c4788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc1d7c23c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf1ddc3b6)) (leaf 0x1121d1)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23d46c879)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xdb5af35c)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1622bc568a9) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x107607262)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a25449885) (leaf 0x128649490))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x122894)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xfbdf03de)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142854))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xe5dc4250)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x11b886)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x110e1a268)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 18 6 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3105209411021441004) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xbb56f238)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc788c1)) (.fork (leaf 0x1c62ac538a3) (leaf 0x144858))) (.fork (.fork (leaf 0xd219431825) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x105159) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1005f925e)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xc758730c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3a05406805)) (.fork (leaf 0x1622a453889) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf5de4258)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdedb624c)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x119802)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10a60d418)) (leaf 0x1fe37c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 22 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1161e9)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10714b) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x64048)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf0dda256)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x12581a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4608b1)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x106605262)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225449885) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xce595242)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe21b41882d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0xfadee3da)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc216428821) (leaf 0xe3dc024e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xb5d642c6)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x1348b8)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1d2394648a9)) (.fork (leaf 0x15224444885) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xbdd742e6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xeddd4254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ae2644b887) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd65a5348)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x103e00260)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba15429815) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc7787f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140850))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb355f2bc)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x104a07) (leaf 0x10ce12266)) (leaf 0x400708de1b834050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 119, 63] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a24446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16e2a453887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf35df258)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a46c879)) (.fork (leaf 0x3605009912c25044018) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xdc5b1360)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c2364688c9)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x108609264)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13a2644a815) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf21a42c849)) (.fork (leaf 0x1762ac5182b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0xfcdf23e2)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xe75c7250)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb85692d0)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1358ba)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1de39c718a7)) (.fork (leaf 0x14621441803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11c888)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1c629c528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xe9dcc252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x123816)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c4568ab) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xff5f725e)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2344280d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc6585308)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x9211404805)) (.fork (leaf 0x15229c52889) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xf4de23c2)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x13a26c4981b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12689c)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023e4788e9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x109e0c416)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(prev h 19 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23a454869)) (.fork (leaf 0x1922a44c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbfd7823a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x43)) (.fork (leaf 0x16a2b452885) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf05d9256)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc74879)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xd95ab248)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x2023c468871)) (.fork (leaf 0x1a62cc49883) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xcd593242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c628c31823)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xfa5ed25c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc778df)) (.fork (leaf 0x17a2744681d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217428821) (leaf 0xe2dbe24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xb4d622c2)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x10e615266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13222443885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19216428849) (leaf 0xbcd722e2)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x42004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14585a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xecdd23a2)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1161f7)) (.fork (leaf 0x13e2644b817) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd5da4346)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d232454889)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x102dfe260)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1a626c4a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xf7de825a)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc778df)) (.fork (leaf 0x17626c4581b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xe05b924c)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb255d2b8)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x10c611266)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 23 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x7f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12c828)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023e474879)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc608bf)) (.fork (leaf 0x1622b454891) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x132834)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1141f5)) (.fork (leaf 0x16a2744c895) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc216428849)) (.fork (leaf 0x15a2ac4582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21b434851) (leaf 0xfc5f13e0)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xe65c5250)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xb7d68236)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x111e1c268)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e23c44887) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212423845) (leaf 0xbbd70238)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023e4788e1)) (.fork (leaf 0x1c629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd45a1340)) (leaf 0x37c3005f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d638c35863)) (.fork (leaf 0x17a2b45588d) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1308b0)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x12223c46889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc8589310)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6a0940a805)) (.fork (leaf 0x1d22a453889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12d8aa)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xdf5b724c)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb0559232)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10ae0e41a)) (leaf 0x1c237c68861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x70060)) (.fork (leaf 0x15a29442825) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf15db256)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdadae24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x106e06262)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13a25449885) (leaf 0x127e48276))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcf597242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0xfb5ef3dc)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1288a0)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xb6d662ca)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x10fe18268)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 1 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19226444885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x11d88a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x5a034)) (.fork (leaf 0x15a2a452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2644b817) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd75a7248)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1318b2)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xcbd90240)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a624c29813)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xf8dea25a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023fc6f87f)) (.fork (leaf 0x1ba2744d895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x12781e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11a884)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x10d613266)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 2 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc458123c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16e2a453827) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xf3de03be)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb2362)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c2374688cd)) (.fork (leaf 0x1822c456831) (leaf 0x18c711620))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x108e0a412)) (leaf 0x1c237c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1aa2644a885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd259d244)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe21b42884d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x12f8ae)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x143856))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x129822)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb956b2d4)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11361f26a)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 2 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x12621441803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11c808)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xe95cb252)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744a885) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b45588d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xfedf625e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19a2b446885) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xc5d84306)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10a20c02803)) (.fork (leaf 0x1131a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xf4de2258)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762744d893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x12681c)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023fc708df)) (.fork (leaf 0x1e22c454831) (leaf 0x2b3))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x109e0c264)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1f23a464869)) (.fork (leaf 0x15226448889) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbf57723a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x60040)) (.fork (leaf 0x1ca2a452885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xefdd8256)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e25c43817) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x105603404)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23bc68871)) (.fork (leaf 0x1a62cc4d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xccd92242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc21741081d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x12e82c)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xe25bd24e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb45612c0)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x10de14426)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14e25c47887) (leaf 0x11662526c))) (.fork (.fork (leaf 0xb214424845) (leaf 0xbc5712e0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xecdd2254)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1141f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd55a3344)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b23244c889)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1025fd260)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a625c4a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc958b240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12223c0880f)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf75e73cc)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b87f)) (.fork (leaf 0x17626c4981b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xdfdb836e)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x10be10266)) (leaf 0x20238468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 7 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 20 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 63] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19626c4788b) (leaf 0x11d633270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc257d23c)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7c078)) (.fork (leaf 0x15229c51827) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xf25dd3b8)) (leaf 0x1131d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xdbdb024a)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x10760740c)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x13a2644a885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd0599244)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x19231c24847)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xfc5f125c)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xe5dc4386)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xb7567236)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x11161b268)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 18 7 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 15 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e19c23807) (leaf 0xbb56f2dc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x13225c49887) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x130830)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4780f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc7d8830e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x9a11406805)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12d82a)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xdedb636a)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x119882)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10ae0e264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [51, 3, 99] (by decide)),(prev h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 13 3 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15623c4688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x6604c)) (.fork (leaf 0x1ca2b452885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf0dda3b2)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023e47a879)) (.fork (leaf 0x1b22644b895) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x106a0b) (leaf 0x106605408)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xced96242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x16a2cc1a833)) (.fork (leaf 0x15a2ac5182b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0xfb5ef25c)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xe45c124e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb65652c8)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x10f617268)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 24 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 1 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15226444885) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11d80a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x54028)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xee5d5254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x124818)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x131832)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1a626c4b893) (leaf 0x124641274))) (.fork (.fork (leaf 0xea15429845) (leaf 0xcb58f240)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x3a06c0a813)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf85e93d0)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17a2744d895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xe0dba372)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11a804)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x10ce12422)) (leaf 0x400708de1b836050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 20 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635468))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xf3de0258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xdcdb224a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1e2304588ad) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x108e0a264)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2644a885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c336)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x19a32c2684b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x12f82e)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1be27c4d88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc8250)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xb8d6a2d2)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x112e1e26a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3105209411822042804) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xbad6e238)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023fc788e1)) (.fork (leaf 0x1c62ac528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x123896)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xffdf825e)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc6d8630a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11221404805)) (.fork (leaf 0x1d22a4538a5) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xf55e3258)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xde5b524c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10a60d264)) (leaf 0x1fe37c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 3 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 13 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xc057923a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf05d93b0)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23dc6c879)) (.fork (leaf 0x115197) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1822f4588ad)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xcdd94242)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfadee25c)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ba2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xe35bf24e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb55632c4)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x10e615428)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444887) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xbd5732e4)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x4c018)) (.fork (leaf 0x15229451885) (leaf 0x1458da))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e2644b887) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd65a5246)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1035ff260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0xba15429845) (leaf 0xca58d240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xf7de83ce)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10815f) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x10317b) (leaf 0x10c611420)) (leaf 0x400708de1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 10 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 20 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44688b) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc357f2fc)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12c8a8)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023e46c879)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x10615d) (leaf 0xdc5b124a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a2334648c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15787e))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1328b4)) (leaf 0x1c237c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd159b244)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe21a428849)) (.fork (leaf 0x1d62b45582b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21b434831) (leaf 0xfcdf225c)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xe6dc6250)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xb8569236)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13583a)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14e23c44887) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424847) (leaf 0xbbd702de)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4788c1)) (.fork (leaf 0x1c62cc558a3) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x13225c49817) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd4da2246)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13225444885)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1015fb260)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x120810)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11e21c07807)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf6de625a)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xdf5b736c)) (leaf 0x1d232463849))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459893) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x133836)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x73)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf15db3b4)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d474879)) (.fork (leaf 0x1b22644a889) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdb5af24a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x106e0640a)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23d45a875)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x122814)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0xfbdf025c)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xe55c3250)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11b806)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x110619268)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 18 5 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 15 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13222442809) (leaf 0x13783e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12b826)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae2644b817) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd7da8248)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x104e02262)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x114a27)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124e42482))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xf8dea3d2)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xb3d60234)) (leaf 0x1111b3)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x10d613424)) (leaf 0x400708de1b836068060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a27446885) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xe218428849) (leaf 0xc4581300)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ce2a453827) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xdd5b324a)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e4708d9)) (.fork (leaf 0x1e22c456831) (leaf 0x158880))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10960b264)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13225442815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd259d338)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1131ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xfddf425e)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x1298a2)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c2d6)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11361f43c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 2 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa44b08aaa9f372a6c5524dd7958a2b0c537895f14e13e767cc8f9d14fd3e667cc8f8f14d13e667cc8ddd14b13e667ca8f9914913e7e7c88f9e9f2b3e447ca8a369f233e447c98a229f233e447cb8f8d141a283c5018a0513ea27844ed894713b93e7e7cf8f951f323e747c78ddd15822a6c5528abf15562aa451b8a4914b229a453f8a9514f229ec5378a7114ce295c5238a35145a28bc05a84d912313e767ce8f8f14d53e767ce8ddd14b53e767cc8f9d14953e667ca8f9914753e567ca8f9314493e567c88f9514253e467cb8f9113ed3e5e4f78f6113e13e7e7cf8a9b154d3e7e7cf8f991f3a3e3c6ee8f931f222a5c54c8a85150e3e5c5128a3b1496296c5358a7d14fe29c45348a59149228dc5118dd713ee283450284a9122d375e4f78dd713e13e5e7ca8f911422284c50289f71d1e27c27cfcf9f1f1e37747ce8f991f263e547c88f8d15022a0c5378a6b14b6292c51c8a3b145a28945088a13140627e401289db13c13e667c98f99144d3e4e50d8f6314393e7e7c78f9f14d93e3e52f8f6d14c13e7e6ee8f9f14b937765278f6514a13e7e7ce8f9f14993e767ce8f99147a28fc5168a271436377450e4f9f9f3e3e745204f9f9f3e3e3c5154f9f9f3e3e4c50c4f9f9f3e3e5c5004f9f9f3e3e6c4f64f9f9b9e37344ec4f9d9f1e3e645144f8f9f263e3c50b4f939f2e3e4c4ff4f979f363e5c4f54f9b9b9a372c4eb4f999f1e3e5450a4f8f9f263e3c4fe4f939f2e3e4c4f44f979b9637244ea4f959f1e3e444fd4f8f9f263e3c4f34f939b92371c4e94f919f1e3e344f24f8f9b8e37144e84f8d9b8a370c4e74f899f12362a7c5cd891f1324bc6c34f7d9efa31527c3cf7d18a53e167be8c509f073df46274f819efa31327bfcc4b1efb24946244f7b801226340054f798012262c0054f77801226240054f75800a26140034f73800a260c0034f71800a26040034f6f801225940054f6d800a25740034f6b800225640014f698002255c0014f67800225540014f658002254c0014f63800225440014f618002253c0014f5f9262249c4a04f5d925e249449f4f5b924e24c449e4f59924a24bc49d4f579076002a7aac83900153d4e41b800a9ea320d40054f4f9066002a7a6c83100153d2e417800a9e9320b40054f479056002a7a2c80900153d0e403800a9e8320140054f3f9006002a79ec80100153cee3ff800a9e731ff40054f378ff6002a79ac7f700153cce3fa800a9e631fcc0054f2f8fe2002a796c7ef00153cae00587ed00113ca600587eb00113c9e00587e900113c9600587e700113c8e00587e500113c8600587e300113c7e3c980069e3b1e440034f1b8f1e001a78cc78d000d3c5e3c580069e2b1e240034f138f0e001a788c785000d3c3e3c180069e1b1d7c0034f0b8eba001a784c75b000d3c1e3ac80069e0b1d5c0034f038eaa001a780c753000d3bfe3a880069dfb1d340034efb8e96001a77cc749000d3bde3a380069deb1d140034ef38e86001a778c741000d3bbe003873f00093bb6003873d00093bae003873b00093ba6003873900093b9e003873700093b96003873500093b8e38a80029dc31c4c0014edf8e22000a76ec5ad00053b6e2d580029db316a40014ed78b4e000a76ac5a500053b4e2d180029da316840014ecf8a1e002a766c50d00153b2e285800a9d9314240054ec78a0e002a762c50500153b0e28080029d8313fc0014ebf89fa000a75ec4fb00053aee27c80029d7311940034eb788c6001a75ac461000d3ace22f80069d6311740034eaf88b6001a756c459000d3aae22b80069d5311540034ea788a6001a752c44f00053a8e22680029d43000c22580009d3f10cc0014e9d8862000a74dc42f00053a6621680029d2f10ac0014e958826000a749c41100053a4620780029d1f10340014e8d86760022745c33900113a2619b80089d0f0cd40044e8586660022741c33100113a0618d80089cff0c640044e7d862e002273dc315001139e618980089cef0c440044e75861e0022739c30d001139c618580089cdf0c240044e6d860e0022735c009060a002a734c0090606002a733c0090602002a732c00905fe002a731c00905fa002a730c00905f6002a72fc2990009397614b80049cb70a540024e598526001272bc2910009395614780049ca70a340024e5185160012727c2710009393613780049c9709b40024e4984d60012723c2690009391613380049c8709940024e4184c6001271fc261000938f612e80049c77096c0024e3984b2001271bc257000938d612a80049c67094c0024e3184a20012717c005049e001a716c005049a001a715c0050496001a714c0050492001a713c005048e001a712c2330001388e11880009c4308bc0004e1f845a000270ec22b0001386e09a80009c3304cc0004e178262000270ac0f10011384e07780089c2303b40044e0f81d60022706c0e90011382e07380089c1303940044e0781c60022702c0e10011380e06880009c03033c0004dff819a00026fec079000937ee03b80049bf301d40024df780e600126fac071000937ce03780049be301b40024def80d600126f6c067000137ae03280009bd3000403180029bcf000403080029bcb014c0004de380a200026f0c04f0001377e02680009bbb012c0004ddb809200026ecc0470001375e01f80009bab00f40004dd38076) (ReplayFast.packedGroup 6 0x22ea8a9c0c1123145467948f2106c2450449a514f923e1714341862ca29b248c09b81e8a297085c4945149923213c44cc84f4a28f213c4268f5ea28b0e1c1c48600a287063c48f514190aa21647af513f8cfa14d4318513d837607a2839c53120e544ee21a843b127144e61c383e2a26f248c48991358b761a7a899c92d0faa270c3ee5131827a16cc0f1512f922a1104896c6af080d44ae1e4912992fe0f8a893c1bb03cd449648f89210b8a41d42b78652a247072c0dd90dd0b8a2482890c8470b76165288fc92d0e361eb43ee5075923e41d4316511d908215bc2cb511b8ba2171486c5119831a247a7ddc93312063eea88bc91b0a6a16c42ac5115902e203c2a88f5f0b2a3d2c2cf5113922a252c0198914a22324643d084eaa20b4414681510fa20a3402881d1031ab544368828d04a21744146835109a2063572883c9190f321324277510599fa3dcc67f51039aae3de46ac5101879e0f8a86dd0db1eb6172430450ff86820d1c7ae85971ef242762b7909ca1fb2464495892d0f4238c415a50fb85720a6c17a50f98386247c0e181bb039624842e2862aa16342c468d50f7a162346287ad0b11a3943ce8588d1ea1e334b41638d2ea1df35d41b08d76a1db059c48e50eb923213ac2778efd1d523d6a874c13903d1439e0dd81e4a1cb24740b481a507c5438e26290cd21463dcc7ac50e184be0f8c72f8f58a1bf0d5c1a88f5ca1bb194449050db88de12147ad50d9832a247a86bc7a5056224aa86acf71070a097a869c5950b3e3d2c84e50d1923a0e1c0b350cf843e24a2855c93507ee42ac1ab8f5ca19b132c0558920a1971a7c49150c99246244434f50c7843a24a2862c92306f2078a861c9330376067c49a83e310de4252860c5950b3e3d2c4248f5ea17f24a410d8977043d42f64108825043624a285dc9351c7e390c1fd50b9926622fc43783e2a16f166c4d18598a16b14f4086891ea1673d8c0098054a16334547ba8d16a15f246c20d85170ab542b60e181eaa1570fdc74483faa153050c49050a7918224ca852c7b31eb5428e3cd87a31eb53b6649a88fb11f23b647718938a1433c3424d8f07123e070c84fc8f9126942762b38f5ea1371ddc84950999f5611ec23a80c1212f016c48a5095917e271c45d50938efa1e044949091847e0bba847c5c50cba181a846c05900ae24da845c9030eee2302844c93511ea3c5c47d4e7d9cfa3d72843cf9b05de392c7288f58a10b205c48d5079865641e2841c97d070142067838ea71eb541fe7838f5aa0fb246c09e851b0ab141ee3d48f5aa0f308fc1c050779eb61724246862aa0eb40ec839c53b1ebd41c640788171ebd41be0da891ea0db06d40e78fd4a0d715a42b98f5ea0d324b43d487990fb5419e396824512594196442887d123e0ea449a506387920f8a830c2b3055e1f5482fc72112554176196891b20b710942a95059925a0bbc82bc2a7054a246482ac4471255414e3eb892ca0a3147c2898f5ea09f0f2c4658934a09b045408b8f5ca097245c246846b096d41261fe8934a08f3de47ae50458a3615c42ce504384fa09dc7ac504182da247281fc47b096140f61fd8934a077247c29885c70c5940e60ff902ca06f1a7c491503581ba40ce34f8922a063243c486892301ba24b2817c9331182271445f502d844224a2814c92d12661ddc48188c110f240a2815c86f07222472814c92d08d6120477b8f5b0f521f6a813cdc11ba13ebe7d78cd6a04b3ebc66a50239f5e334a810cfaf19a1407e7d78cce9f533ea45c4501d9f522e1a80dcfa9170940667d48b82a02f3ea45c050159f522dfa7cfcf9f16393e8e7d18b08a0273e8c58350119f462c12807cfa3160540367d18b009baf375c574500b9bae2b9a804cdd715c9401e6eb8ae2a00b375c5704f9d9f3a2b5a801cf9d15a93e667cc8ab8a0033e6455b4f959f2a2a427ffcf95151d3eb67d68a749ffb3eb45394f8f9f1e29927fdcf8f14c537766ee8a549ff337745294f919f2229127d3cfa714653fde7d38a309f273e4c5104ff59f26287a7cbcf9713e93fce7cb89f29f1b3e344f14ff19f1a27827f7cdc313993fb6498888e9fd724c44394fe9924e1b2a7f3c9270d7d3f9649885dc9fc724bc1ea4fe1924a089a7efc93506ae0e8c1fe4ef79dee1e5c7ad4fdd925a1f543eb8ef713823d6a7edc17112393f66496836b07de0bda7ebc92d126a0afc1fd83f91c860dac17b4fd58d4a248a7e9c41b084e3f4601c89149f9f17142e88fcd8326247a7e5c91d0cd23f2628d86009f8f037448b8919084a11d42584fc5864a0c7c7e1c33d1eb93f060da81929f7f3eac04184b1083a24527dec9331f7721ec45e4fb983ce248a7dbc2ef1c7e0bca7dac5330a7e3d7a7d9c92903da08dc10b4fb186aa0d747ae4faf99963dac6664fa996f63da45be4f9b85e224b27cecf99157a3e747cd4f999f2a3e647d44f9d9f323e7454a4f959f5a3e5453b4f999f2a3e6453d4fad94de29c47d5cfab123211e448b4fab810e245423f89169f532a4c54d8aa29f2b3e547c78a669f2b3e546ee8a569f2b3e447ca8a469f233e9c7c88a349f4f28b45178fa59f4a112448c4fa580be111448a4f9f9f463e7c5854fa395fa3dbc57f4f9f9f3e2bb457d4f9f9bae3e7c5754dd795ba3d9c56f4f9f9f3e3e647ce8ad915b62b0c5628dd714f22a547cd8abb1f43)) (q (ReplayFast.packedGroup 6 0x33e2980d27119f54bfe9378d28a5fb49bc69552fba4da355297cd26b1ac94bde9348d6ca5eb49d45cc52f3a4e630b2978d2671b593e8e7d18b1aa5df48ac6c952eda45a366a7cfcf9f1665416e82d891aa5d715dc2b58f5ea0cb0e648328932a5d30ab41e483e2a5cf24cc3bb88c0a5cb46ec0d652e3a0560e1c45d52e192320a7c05080c6a5bf24740b390d1205622ea96ec91d0112410296dc3bd12654b6606e892d0eea245a96bc91b0aaa3b142a952d58efe245a969c5c10aa53b1e2ca85991d8e4ac28e9c9191f4a110c8e952d1923a3eac239929502cd4b1e7d592c6a59f106c48a52cd8846105c49c52cb922e246c2aa861909754b2643d8934a58f17ec08081669f833f0448f52c587360f0a961ceb71eb54b060da81e8a57f03dc93152bd92d6182a95dc1b5037a24d448f887b11f14ae62a9855b101e4ade7648f5ea56b0f347ae5091925a037484852b3a0e6156a958cf511ebd4abe2e38602a55b24d41e48920a30f461c1f388fca5573ab486e52a99d5e3acc86e52a7923e1754246862aa54b147421f8594a54743447049040a543456c48d529f80fe3d6294ec5c50c114a6e1f28935230e4a3c47c5299898613247ad529781ba246294ac0f912294a4e2e185c103d14a462048914a51f0714345891ea51b247c7af90730bb218b2945c5210a3643b2944c2f312594a1e1e383faa50b182448e52839232026c03f80c2a503159c2ce527f922a03e40b9527d922e12c48d3927b88ee478a93cc917096212ec3b487711d5e3d6a93bc0a51eb1400e20d89169f3b050c0a7891f10f63fc6839862c9f1b470c49a4dd795362a827cfcf9f1f473e8c6eb8aed15f13e5e7cb8f8d1fde272c4e48ff113b6250c4ee4dd79bae3e748008aab1552400c5618961158949d648d8b8d0b722e2a939d273124249d44918c21037a307a939d273126a30843428c1ea4eb30848d78c1ea4e730848d48c1ea4e333c47b88cf2a4df49bc48c8d210566348a937cd2321ae3482936cd4f1eee3542935cd612426357a934cd671ef635a2933d267124236a48278da6a4cf36a48c98da6a45b36546cb922d2473461c49a522da45a48e44995265828605b2931c14b02d149862348f5aa4bf437c824525d92320314060895b05de0bcc7db8e351cb23d6292dc035129200ca92cd06510f640f292bc10124ab246c2d991bca4a7315c3588c58a49b31a463586c70d8624e2898d1312499494628d8552a49f21ec853524d8b66248a8face2f1c5a38a48fa524b923e392c724818aa49345ac82e52478c56247a922c92109a6173c86e52438a3616542d985b924830794491523f8b66459a917c9210cd648ba91ecf751eb548ee2e58157123d48e66ca83991b2d48de07a80fd21bd48d6304891ca46736e46dd5231872e0efa917c5c521b948b66ca90651b2d48ae6c6902b1b1d48a60d78920a44f37ec7ac5225896a245a911c205126d45c611e9170a44324740b38fdb071e051c7ac521f80fe031c6fd8168a43b0fcc49a5209a41224d290dca85093a2a1a90cc08b04bd485e58f853d1641485629c8938a4270cb41978933104624a2908c92b0e1626dc38451f1858247c2907c9390a72105c2ad520d880e2452905c1bb036a06f449a891f241321ec9015207926a461c9014fa7843225148164f939f263e9a902c14d02d1477e48c805b23bd480e47d8934a4030a0417751ff8836101a8fecc570d7a31628fdcc6918d607f41048936a3f3208484a51f5923246ec8fa51f7923209ec8ee91f59eb201fc06351f3923224848dd80c7035606c41e78df31eb147be8f7829b0542470c7ac91f184ea3e6a8f7c2f305de09ec8e151ed9c8a45ba8f5c921029a026c0d851e9847e477417751e7924246ec7ac814d0351479603f80892385478e246849b1eb5478643d88fea3bf020c8a951dd84ea09ec8dd51db91fa24d28ecc93511ee26bc47e51d78e1624aa8eac8f71269474e8a991d1810624528d3c4b3122d46be8d791a6a39f3eac8ca51cd923614742108552a39719c433a89210286247a8e4c34506860d1c82a8594a38f022c04091c2a38b16fc2dd81e8a3870ae415f8f58a38318b448f51bf82de24728dec91b084a20842a9505d8656417449451bb813602847ac51b992661ddc83288c0a36f24840d58dfb035d46d63518922a36724740a1816ea3631b943778938a35f073c3398920a35b24b43cb87ab0fb146ae153892ca353072c0e98923234f19dc48f51a58ece1dbc7ad51a3924603740f150cd815243347ac51a1925a1f6477f87d4a33f195c33886a2a30f461c445891ea33b246402e80c2a337247c0ab81929f933f2448e519982263d728cbc4f51231465648b84250efa12c28c9d19107a624d28c8c8cb07a224828c7c933103a4194461518d85ea24b28c2d185128a3f428c5d187072e46264618932a30f41941d08932a30b24546f88df90061460e0648918a30312ec48b517f9e3e3d6a8becdf11bf23f4c48b517b9c7239548bccdf11eb145de48f916f0ba2055c4905175917624ca8b9c2bf207945c6394892aa2df064448f516d877224ca8b5c51b123545a609c891b22cf146c2ca51658b8a172c8b1c1ad1241458615982a7055e24b43ea915f8e4a24aa8aec91b01f203ec48a915b8836154a815c389205624ca8acc93503860e5c81e51579d0e3d728aac9331036) (q (ReplayFast.packedGroup 6 0x499a7c4cd851f113eb66c18f889f1736047c552fb9a924bea80acd4725f54c066739300a65f33949804faf99923eba996ccc71f5d40966629024a62f330c81250239982408a98accbf2045408665e9020a5eb32ec810501f9972407a990d321194549ce9398c8aa64349cc643531fa63e31c2939d31f18d93fe67fc8c5ea63f3fe462d4f7d988e3df2983cc451ef93e1e6218f86a60b31047c34f85987e3e12979cc3d1f093e0e61d8f829f0330e47c1510fa21e3e027bfcc351f013fe67fc8f7ea21f3fe461b5309981e4c22882cc0d26114c2e605930aa21b3024985530d980e4c32885cc0526194c8e6019322a64b300499150f7a1ee4c9298ecbfd26493fe67fc931ca1ef3fe45ff530f97ce4c3a858cbe5261d4c465f19310a1eb2f84988531397be4c4a879cbdd26254ca65ed9328a6572f649945319a6324caa993cbd526553fe67fc9326a6332f5c7fccff9177149be5de8ff99ff22e7a97fcff917453ea65bb8fa8a5fb2de47d4501d96ea4072881cb732039406e5b8901aa2132dbc80d501996da406280bcb6b203149ae9359016a4eb2d9c80b4ff99ff249d2935cb691ff33fe45a752f996a63fe67fc8b38a4d32cf47fccff916454bde5938ff99ff22c42807cff91629404e57b9012a0232bd4808522ba456403a806caf1201d3fe67fc900ca4573fe4579500b95a6402a977cad1201540265679008a00f2b34804522da45a401a802cac9200d3fe67fc9004a45b2b2c7fccff91559375e7fc8ab09f2b3e546eb4fff9ffe375a7fcca9d1ff22a227c9cff915193e5e7cb8f92a6634cc47c950279b7e409a7f9c9c91fe54bb64e58ff29f133e249764f8b9f1648b27c4cf8925dd3e2e7c5922aa5f74bec97b526da4da49a297dd2fb25f149b6936926aa5f74bec884526da4da440a97dcd4d25f549b66a5926ca6034c0497e5303a6064bfa938d27124dd4c6e98d9318a6034c048795303a60643d2938d27121614c6e98d90f6a6034c046895303a6063442938d2711a1d4c6e98d8d0ca6034c048855303a6064432938d27122094c6e98d910ea60333bc980530399da4c0a938cceb24e14c6e674931a9eff30cc7bf5309a6124bca985d30b26094c369869306a6474c8c98f5325a64a49ca98ed31d17f64c82993cbd3264d3ea67d492f4a03b407498a501ba0364c5a80cd0192659405e80b932ea4eb49d45b29014a01b2bbc8065005958e40127c8cf911f593fe67fc8ffc9f233e447c74ff99ff23fea7c8cf911bb93fe67fc8a431fee281c7fa4ff39fe63fbc4ef53fb85064fe696a8928a7ef36f46df9026a7eb1aa49c151f784ea47da87fc33d21fd4ae695c891aa1b7436c48e525da4ba24b288ac54f222941861539060a10f421c4965093a12624b290ccf712431474e22391d2a5a311d496852bb83764aea95fd2bf12394fce2128916a3e347c4496519fa33e248a8dac0dd236945a609e9168a7e3480449653efa27a248a9f6c69f1245423e847891ca117422c49953eba426209a92dd25b1229461e1db8932a32346448c353e9a24e248a889d1131fa143ee87d892ca7cf3db403d4f619ec201029f2c1b112414f8e0d58920a7c33dbc07953df8316247a9eec3f712694f6e32a8920a7b31a8c49153d79ed216ba9eac6a712454f4e35089229ecf3d9c28153d18c9624829e7c64d12414f363278920a797086449453c9876e24ca9e3c8f512694f164798934a78713c448c53c1806224529dfc627123d4ef645e8932a777194c49053b98c0624729dbc62f123d4ed6316891ea76718a448f53b18c0e24729d7c60512394eb62768918a7571f7449653a98fb224b29d3c7df12594e963ed892c9ed73dac38b53a39eea1e529d0c70912554e7e7bd883ca73b3dbc288539b9ee61d829ccc6db12514e5e7b98272a72b0fe449a5393835224829c8c3ff12694e3e386892aa71b1c3c495538b8dbe24a29c4cf770ff14e1e0b5891ca70b05a448e4feda0ca3fb27b2cf6500d14e0e0f48922a703156448d537f878224ca9bec3bb12654dee1df8932a12b42544995379917e24ca9bbc1e312454dd60f38922a6e70bdc49653718aaa246a9b7c55b12354db62a9891aa6d7155c48d536989de24629b3c4eb12314d962798918a6c7102c48a4fb79f6e24b29b0c0c512314d7e2588916a6bb12e448b535b8c0224729acc0c712314d5e177892ca6ab3dc412f5353818624629a8c7d512594d3e25b8916a69b00dc48a534b805e24529a4cf6508a14d1e36e8928a68b1b6449453438dae24a27a0cf511e814d060a485d7123d413e383892aa327464c8278920a67f20644088f5ea67b3dc43a7533b90ba216c49c533992660e5c96d4f419e824ada91cc91b20e61562832d06524714b0e27591971de23c4c9615337923a11d47e553359ef20c72999c5c522ed3e5e7cb8a0aa6633e5c5045275a4ea2e3a997d27517214cb693a8b92a6572fa45f6532997d22fba993cbe917d54c966088c14a647304460b53219822304a939d27318494c7e9398c26a63b49cc6115271a4e233da98dd27119e949be9378d26a63349bc692526da4da354a935d26b1ac549a69348d6aa45748ac6c8522da45a3662933d2671b554c5e93a8b94a62b49d45cb531397d22fc2988cbe917e54c3e5f48bf4a61b304460c530b9822306a984cc1118394c1e9398c28a60b49cc6155303a4e2) (ReplayFast.packedGroup 6 0x53cea798922a9f312fc2638938a9ef315c0f78c58a9eb2d3408c8b4aa9e704e49c154f1a3524dd2a77c8211fdd53ae75694eaa9db3c647ad52158a6a4852a75cea7248d53a648f88831e0e4efa8cdd3151a86338498d4fcf9f9e466c49054e7923246ec9ac5099a132539623a8918a9c7247c8f18f5b0baa4edaa70c57b0af23d7aa6fc13903d55376153916129b71ddc4964fa79f4e24a279ad36d25ae3cd2a6cc86d0f3a1adc99e54d7925a41eca4554d5923210fca69c47326cd5346496871f26a1533e496907b27495336213935e9c83431c720914aa9973c7490854c9925a522c39094c79e0e3f72a62d1a91269530e5a692eb1695530621b906b0b2d464673c919129423d72a5fc9290472452aa5ec5bd2977078481954b992321e6c78c9364a96f246432d9299232d52d648c865b25324522a59c92d0e4a50e284bc47508f6425c48c54b1973648ec5ce54af993e3274a5586ed0912124c7ad54ad9aee3ec46ba54ab993e3274a4786e71271522ea45892ca55b19bc33d92aca44707ec91154a988f610749af507b8f5e41eaa53d34f294b024c0478f589dc724b438f90531dc6219aa51d0b5233139de48d81131cee3a049b8842727954a5e35493d30cce4a5aa50cf6f2281527e73c8f5ca93b4d9c9638594a8bf1674940945ea93724cc435881722e9526648d8933101e4ef47a19380a92f10f43939348a92b10dc835859aa9273eac04192cf26bd524655580a31551523e64f86f319395236635820718d14e7677e8f5b1d563ab49ce548ba74a26f482954899c0a46627f1cf5720e5451e48e851d0a42245404193849e6b3cd48a3507f9d5e41faa08d4111fc54a4648a929113224d8aa43c87b248d487e48e921f123152168f18883248d520e420856f0b3152062b79050a8f31abca3c547fa3a61652a3ec92d26ae4a2472b9042a8f7203c9c08f4326f151b6496946b047e395c9ab8fb728d951e67d580832419498623e9260a8df24b413b946ea8ef21ac40a86ad271151d618f83251eb951ce41f8f5ea8e334b4a2d8d2ea88f35dc8a08d74a4d7246c99f905aa25b44b448a53fda2ea3ce4853515592661df48aa51e9a3d224b27f7c23f125148ae496823f23ee4d5a896c41d2259516e3e2945a9f2f403c7cb900720222c5c915900d167e503c80b8fef20262c645968b451f463e7c5988b471f522d7488193fd25fe2d648848baf175649ac5e38bc3177e44149889313285a4c1c886910b264a500498292f31f0231946318c6118f631dc6398c95192232349968caf1956511aa37d18d1c924dfaa36c27b1eb151ae496918d12ea4a22a34c7711eb5519e7a091c0a82350440eb54659bf637d49ef5463901a51864409378a8bf15bc7af545d83e23d62a2dc7bf1eb551666ef800d126d515e4968919054e08fc92e545589163d6aa29cca928a3327c3768c9ca89331f463c94052891513e43b9188a89b46ec9f2544b80fa2452a24cc95192232b46549447a62e511698a8ce319c2502498d8d432029510e33586752559510649a8671124150fe33c866d25594806496823f240150f61e48934a87701f40428f58a873414c7828fdca86f0a143bc8932a86b090c4945433922e10948d3501fa03e3372939d273194d50c66448ca6a85f32246504f7f98ba31ba7fccff918e93e0e62e8c74a63b4c747c150f7a1ee3dfa994d31d1efd49be9379328a85b2eec9945327a4de4c9aa15cbbb264d49d693a8ba0a4d749ac5d35269a4d22d42a14cb3b16a13e469348b56a81f2cec5ab52f796262c92806cb13165548b6916900ca00b40148065321a64249ce939931fa63e3fe67fc910fa21e43de87b9319a63249be93792ffa5fe49ae93592f9a5f249a6934900fa01e4bda87fc34521fd403e807922ba45a48aa849c777212548b66eb922ca5834b044914f979f2e503a998d3311f213ffe9988ffe9f2b4cc47ca5427a662503a990d331264149ce9989272a63f4cc498f4ff9a6623fe2887d331221d43de99890f6a6334cc498c526fa66249ba97fd33125fd49ae998926aa5f34cc497c5269a66249a297bd33125ed403e998900ea4574cc4915522da66248b27c9d3311f25375e9988dd6a84b1f2c36654238f96129aa10c85f0e65507e42f857ea83b217c2a1541b91221b02a0cc8910bbd505e0ec82d8a82b0d9c114541387560a22a08c3d907ad3e661ec81049f2b3e547cc540f9f2a2aca7ffcfff281d3e4e7c98aae9f233e44557540f9f222ad26ebcf911bad3ff67fe8db4a5e34bc46d9540d9ffa36ca7c4cd7d1f11502e6bd8f889f5b35f47d64ddd9af63eb297dd2fb1ae5405680a8d72a6034c046ee532fa65e3772a04d3011a71501e9978d389f5f32cc7d7532d99664cb2a02ccb12659500e6408c98a80331fc64c53099902326a7becf7d18cd4c1e9838c66a61f4c3c98450b1a1624c22882d30f22094ffe8589104a7fb2ecc5e552ef97622f2a805cbb117993ea65b08fa8a5fb2d8497e4f9f9f3e2d22800d00120153e667cc92ee9fdf40049774f939f262a7a7c8cf91153d3fd66db8dba9fe7276c7f94ff793ba3fca976c9db25d93e3e4ee92eca4db49b46b85303a6063e3a6eed3031a754c6e9818d34a4e349c498d4ffba4e234c27c7d2711a6d4c6e98d8d329f233e445454f959f223e527c9cf911f254bc66d292f09ffb368c97852679b42)))) (q (q (ReplayFast.packedGroup 6 0x443eb01956d221d4c66b01956d26314bfeb01956d25fd4be6ab6960325f1403eb01956d201d3e7e7cf8fa8a5fb3e7c97e5331aada4cc27ffd56d1ffd3e4eab68f929baf55b46eb4f91aada580c7c8500dac064032916d56d24593e567ca9012a84f55b4a135273ac0655b4939532fac0e4cba7fcd6032ada3fe2937d6032ada49ba980d60726014beeb0292faa5ef580c97b5015ac0a4052936d60524d9501eb039406a637581c98d4ffbac0e3fea934d56d2c0649a2993d6032ada4c9a87bd56d2c0643dab2cd603162d595eb018b189f473e8c59855cbab962472b2ac04526d947468e8851b1239594e7578f131eb55946909928f26ea1a549b6551d92561104a8e564f850a4fe2b26c5b31235592e9a891a127521daca7656499d12527ab23d09d1241591609e859cac8740ac8c983e2ac8341ec7ad88c9213d58fe48f887b207558f648c9299278558ee4968721275558e64998769110640ba701ce031cae5046a0881d4ac6f15b42b08938ac6b01741579152ac673e9422195b1ab62454ab18c0dd122e1ddc24094ceac5f419443d9048ac5b188448f562b8dd61b8c49c56298c3e469a73ec93510f64f1a745ce8b1cf9589e8ca8928ac4b24741c391beac4721249c4562192324d944cf9366ac3f245c239841b26bd58768f18f5b110643e2b0dc1f50d6224a2b0ccc9f0de23272b0bc3c51eb958569b5862126f13d9612080431ec9584e9d591d71e0e3c547ad56119e0e3b047ad87a7127140fe48b841b207d56e6adc85c51239583e8329378ac1b4bd4810960bac1250ba711cdd51c4624da800c2a7055e417e82f892c9f4341fc9d25341829e4d044904f9f9f462cd47cf4f95aada3e545628ac31f424002b04ccb52ae232dab03cd092c0e24a46859609286e24b2b04cd0927f6342ab03cd0925aa342ab02c3471add3e8e7d1960392362c342908b0eaadb245c5028a03084e246a800d427200153dea7b956d125158067888f5aaac716ccab1550f9242134ca8755599f4a5562affc42526bd57f648d841b0a3a4db2afdc87b205d57e633886a8abef21e49de55f590f64b9aaf9c97926f557c64c7934eabdf4c0c97d8d431a8a34fca9b8ffaabdb2a14a528a86abd70514af4c0f702e5579e1e195e584f23d628e8c51d23a24a2aaf1cc5703ea3162a5fc929084e106ca5f81ed12294b969728920aa6b434ca9a859eabc31894a9e8fccabbf3d8c49b55dd811a02447ac55db847e090c9a850afa15e24526ecd1531bb24d62aecc51d26dd575e48d852122d63f6aaeac11f1241574e33586a8aba30ed48ba525fa4be24d2ae7d42924e957367d5847b25bd572e04190ecab9337d48b755c7884e106c48a81ed26953ed67da9380ab8b0ab47ac5513923e4a3c9db93bf0ba621eca8951ab8eee46ac8494dd39ba624daae1c77b0eea4f24ae0c32b125156fe55584d3155156f69e68eb7277556ee9af95a3234d56e69a085c51fb556de490909d277556d68c489bb214d56ce0a485ef208156c6157892aa51f46a494755afa0e6174c9da55ad833e4d62ad5c65712414e1e07b8145270d56a62cb89a10b31569e49988812779569678290f8ab473a9c77e94ceab43052cacfc0f71fb5557e48d955f270156761c583c2ab3724d41cb814524bd56669b38ea926d1565e09490ecab2b246421f848326cd564e741949eab23047c9f1558f8d724e22874d0e91245502663e8c95265a24b4a9b8d3d18f255cc6488c9f193a32bc11293171eba338ca469408ab1b35dca508d74aae724b469e9572ab17336c8338cd8a94352847d85589822e48a2a88d14f2a21561e635897318d1561662b81f718b1560e0e19374ab0306d49ba519b9556029c554540998e6502464690151956466aabfcaab09962aa2a80d32516aa5404995557d974a2efaabdcb212a7a2c7aa80d501177d55e61ca8f58aaef34b46979575859a0b2c7ac5573aa6e5122ab8cc9f12f63272ab7d07b27514bb697684031fe555b662b86b318b13cfe8ea8f3f213d4ace959891aaad7202c4098f5eaad32c847da8b1eaacf31ac1018c68aacb46ec4905563924604f49bb5561924604e49bb555f932a4dbaaaed2ed080a3fcaaadd5310b2a55662739152aaaf411c97555559d163d72aa9d15312c2032aaa8cf5d064624a2aa7c91b26de4db44099072aa832efcaa0554d829a4102a81c5c92a05552e71b90beaa9348ec8b155479e2a1eac64f8d2d28915516340954390f64ed2a9dcbbf2a7555069959324aa731334a9c551d92561c84a8e553f90f64622a9ecfb51ef6528aa9dd32b264a3e02a22cf83192632bc98b8f7f191e32aca224ead9d523ab49e85539a19a13147b98f5aaa6f34b43dd8d2eaa6b4bac4909533828648a2a98cfa502561652a97d0df272954b640793bcaa5743348b15529a0e622049da528fa51e24d2a93cc9f04463272a92ce4922dd548e7598f031eb5546e49a84c32a364a62a90d51b1eb541fe78c907eaa3f34b469782bb05823d62a8ec6af209d546e83d8879213d546649694d70ec63d6aa8bc7630ed64a62a8ac14902864372a89c9352a2306ec490550f8bb64f42a86c92302724ddaa85c35906a63d72a84c1b51241541e2209364aa0b13342628f5aaa0711c49dc4eb5922a246423693651d6a4d8aa80d017174953fe9df8eb3276953f649a87b510a2476aa7dcddd2819) (q (ReplayFast.packedGroup 6 0x4752b44c7212cc959ae83389172b9a59acb449001125a03749ab92d5084a146cb45913928fa468c1a3813d2bae59ec32e91f512415a2e48b95cd2d1224b4212893310425a1c8d156898e420d0c4955687a2d64b1ab42c01712295a0e6a196819f5a3504936567f8a6a14e48d89072abaf245ca9895d6acfb35fc8778ddc9c6731ac3628c68a3f3247c2e293b6a953528c58f5651a606581c6a18ddd1f5a49b46bb8d4111aa34bc7fd4ed39da63b542ce5679922e11d49af566b922e2474ae69067084a4004b35967901ba59447db935725aa59ec92e8fa51346197449094a9125626dc8fc920d1292539c9ac8e3307c6067c9ba51f9a5aa3eac2f994e71c6609f4974893323f224d2a54c91720ce0374b289001084a4d5c96a94a92cf726749af54a9a0ce400406e965126ae4b5492e805d29522452b28c917084a1dd4390892b26be40fc7d584752c6a2452b3cc92d0e420d0c495566b868659aaaebd25d08ea4d7ab35c91d2002146cae6906712561c8449680dd068e4ddcab1953123924972963c13d26d959de247923ca0b358dcad455cd868a573434e8917084a41647d5967703c2077496391a72cd620844888905125a24d49b693710a42146c94595d7123a4344815838d071e4de48328621123e599cb27c147238642aab35c1e11f561a7434d966b123a146c23a89192002454c1a39530acd724cc0f0869d0d2e1a6cb35892d0e420d0c495566b870e59cc83387d32cd644e48c9947d068e54c42ca925d09b259d49a0814d21b959ae7d5842520ae0a942ca859f12562104b35905faabe3b2499f52c79f56419c21292d50efa26e436993571266400448c8475258d4166ae6869b122e10948c0935f1e064b544dc876f125a416406e89192cc6111c1a1892aa0b324b4833935720b240041549366a58f24741c3966aacef3eacae6869d122e419c4329677258e24cc82f891d21a20e1c290964f2081417e23a891901ba0d0c82f52c783be3eac34e8917084a20843be8911120a469c4968ea701ba3f1c48c891d08ee587c48a966b24ae40ac1c38fdb26f241947868f5b1eea0e3c1c683e107b63f5c92f81511eb159de1a295cd122e1094b3b877d120a469c9638934acef21947d5869d0d36419c4999677123a0e1c87690412ce6593e704905d07024deca4fc341067a527ab3bcfab08ea2464800834722a63e9491f52c79f561a6c963891d08ea246480091531f4a0d1c91f52c78d3a1a6c1a3834312561c8449692c7123e59dc91f9671a0ae474ab3bc49709220d0c4958721125a1c64391834709563eac83396772002474c7db92890b2a56a415c85210a3e43b48158387071e0f6c499882126f22204b1b94e5a5d6479ab3bc34312560d1c75384ab1f56246423b91c9088e1484876902b070e24cc41093791e1a3d6c85194cba9964da2963c1c303d5573648b95cd258e24742d986630d52146c212967726be40fc7d58475122a2464800963522a642644958fa510961652b3bc51b20ce109496a877d137224ccb3b9357228a4004a7252c78b664b1c49996710d52573483386670cb22464490900123ea44e4a3e87212ccb0d0c49556718d2a59c49638932ace359c4b3295cd122e1094b2791a72cf21a5421296512cf6247c30c967326dd59467d58695251e1a448e58671124259cc0f596512cea390c48c83472a62460c8a98e31237559ee34a8935072e594621296732ca246f49bd5679acca5734b388917084a1a54b3992c72cef59449e456739f5659cab27cfab084a593c3be93c92ca259ce29085fb21d959c648b902b070e59b291ec49f247a529294bc66b124159b649988210efa45d2b32d195126657341c38917232a24cc212935f2c9e4f2436986952ca21484965891f267224d48e5916b237d573648b84252b9a24ccb32966d2c9e26e4369892d0b664a5cb389673279159d67d58475208159ce2d98933122e4174290851b251646fc7d591cb259624d499c891eace35734b328387126559be3358671123e0e5c49a566d922e10948d3935f1d4e59b4b3794c9068624aab37c6910d324a5ab36c917084a4d7c7d591a71d4e5994ae68933068624aca6480dd1f8e2464b0f8915068e434429080f92c9a111c2ca566ba5164db2b34c5fb1fb5599e48f81451fb638147e65665922e109448e85b32cca469c9af8fc71d4e53241a1892aaccb247428d8917084a1b4c9b65663a6ce594c8cb55cd922e10943be9195234e3a9cae6892d299224acb31891d06921c74395882103c2077c21285b30a36198c9fa855d1d2a3b6c1a58e96acc716cc96355cd8b665732b25d0a326d1573648b91951f561df4963891d1f8e11d448c90012132454c7d286630a360d1c2ca54c79d4e531a963c917232a1df441092c723793a5e3488ebf0b2a167474b8938a58f4b8c96385212b9a2452a63d4c720a53a2e7068e8aab3324b49b495992c95598641094ef2295597e36a82432295597690983b322e9596e333866120274fa44904fa9a2b6246a7cbc935078a3a0c824556da352070c9ec55ef8b66246aa54d4a9122d45c68b8872526ad581648e80f92b95581eb0396052bdd5026b03960528115116b029607288955ceb0396052ae55126b0296072891551eb0396052a8d580eb0196072ada58147cb5303ac0e4c0a938d60724e14c86ab6960326414c7eb01956d263d) (ReplayFast.packedGroup 6 0x537e0e791a9123e1a2c49a504d923e529c8b757838cc605841c6902b214e419435497830cea19aca21893520922484914925f06ae413408f83470b395e0ea4d902b214e0e340b086a92f064dbc815917502c2429c8328fcd22de247c49986a902c60e3c0b2882112524ff4a4d891729be52f4a1c934f2cee5294a20953523922462a9ac41b122a40d449697851f4a016ca9a578588362454022934b2b8e07d4495879d267950e6499902b22ea20740b0838d104224a4853965d293611ac23a8919206a50e4121834707020d141ed96df1d1648a2a6fc41b122a05848b7891f20661aa40b1838f02ca07aca6f9785294a4d3c235848108ea2464b1a83471256556ca98973b23be535c9d2945707ba4294b7c5785a88254d47d295c71256111c8e9829f12315e0eaf0861b123d5e069c093791e865cf2bbfd4c90a363f6a8cfc1df120a467cbb889210d16073c48f577da1ba4eec26b8f1d1e26160c2c2919d24215dee9c8836b25115de61e3829b07c55dde0ee970320664f544da94c4aeeb5cecbb9c1df27a95dc60ef93d8aedf245c3bb935ead4b043cb52576da73224a2bb5c6472b515da62b28938aecf111c9b35435a34e4d7c7839260a0cf419ca1a5765a1be497c7249394a5bb4b7494f5763a7f61dec4965761850224a42128916a717037417c50d7a1ae0acc48c5347a68e26549c5575faeb2247abaec14b02e55d6e24e891eaeb3245c8f1934ea277125c248913aae8f3d640a89746aeaf428c9b351139bfa444abaac44722415d4e496968926a15d4686b974fa0ae0a9c9b34e8da7ca3a348b1574da452397c9f2574b990a561c641537d873e09e49be57499bf645baba3c08102e55d164bf9642ae874a3c9ba5741926a221c3e08857278951fe82e8916a3bf477ca3f573f8d7a2452b9ec59f1d924302b49c08b2d255ceeb388594ae6b0d1cb9a573987924822b9bc88120e95cd61a2923eae6741fc84f5441878e0f3ca204f4d9e9a427ab98d28f24815cbe42893c4ae5b571c49553cf9242427494c93db13664f3ab95d539036a4f92b19c43f2c655ca684e8596ae4f4bacb8b57259132152c9da5723ab8e24a2b2bc2a707c53e2648b876909364d3ab0bd3dd272a0e94b0b4e978d2a3a5aaadc2b32ab549b69368f889f5b49b47d64fa39f462d1a7cacf952cad46463d687b1127153262968915020214a448e523d9eda48f2b20d6411269578683295e09c070fb47015667acce2472b19d6331231570e3bb95c29d4f3a9ca644e899d124642a37d46f12654b0e9618918ae235c4448e5707ae0e2462b2fd2132cbd59869099660a24f449c49156d9adb224ca89ad135124556ce81595b2ac6b58d448c5387a70e2472ad0d5a112395516aa2891ea9b31daca6c51478a36451a850d28f21415976815965caa635c0ca98555daaba2452b89c91508e65c4ab90c86d26795c7e9099094ae3b48ec914571b8d6a4e22b8cc39f1eb15c5e49081bb079248a2b89c41b2e255c561ce8f5cae272454220920cae23197c94e5473908a51cab87cff7002a3e3ab77cc8d191e5bbc642570d9b3a36bca0653c7a0ca4f1ab85c91708ea4694aff5709a72a25bc9c850a58f564292929d58524a624aab83c47526cd5c16410892929de08e4121892d12561e849a857038b7a04f44915701924619ac9ec56ff9ff63512b7ec933104245d2b7dc917084a59e2b7cc935235240f2b7bc9230cea4f62afad5f512655bd61408928a46324cc4858935070e48c2b79cb9b26822e72b4cd69912355bc683283b1214d51e60419478addf320cac38f7eaddb0d7c49b56eb923e478c9d95399a73226dc9a255c99bf65722b74c425123551e648a841d28f15b9e8399698ab1759f4ac58ce12d1d51e60418915088651e2b72cfa500b6165a955cea9255549de04e9276adc74094b478ce12dc34c54811960919495b7ea4c945eadbb16cc48d56db82024e02762cec51d921672823c11f208d5b6643c8769214d5b5e8f193beadab0b04b6a4ecb9d963d7aa43d487123d5b5615d945b2da73db47ac55259c965492b68d147123544d64879134a47b38a40a8801d01324f9c24e923d123d5b3e6fa8f58ad9b2cd459f56cba76a3c349db56c9a59a469ab63c92d048a4d5ab62c29f22015b0e48c915323060ab48dd56c19ef63d72b5fd3c91c864deab5ed06502fe4ecab5dc917125a1dd4a6356b9a156395c92f559b926a0e5c0a381452b363d6471f90aaad6f5014656931719c632a498a8ce12602329497a8cdf26064bec6a18d451a7a43c47fd56b599c2337c9809606ad672aac554957f219a2482b58cf5d063e0e4c9bd5047a986575c82355cfa64a4c8c5fc942b2d42573ab57cf8b2d5b3504b55d26d1af1596648a8ff700323e3a808d0112cb15aa600b93e6ab37051449a83972b36395c85556a7923a146c7e793b0ad4b04247ae56a38b1616149c056a1969a15c45a5568f99c64c0498d968ea97f1094494832b050252fab4fc4771eb55a760dd9382ad373d0c8285699a6e226849b556978ec61dac7ad56958efa245aa7bc1451f995616ac294f712295a4e0408f58ad234c04981968f9a864052b46d07b1269531e9af94c7234d59ee9af8ea7234d52c65cd8b9d2962174449055d7969a2d2cb45c5710246248296ac5cd2761475648f93b7135e4eca958c31f073a4dea79fcf3f2562))) (q (ReplayFast.packedGroup 6 0x4e4bbf9703123224cc44e89c7126a449c490865d2ea60abc495978113363e94b19945f122a51dcb1189290d7659549a55753924219748a983472a615e368aa9376a22b44542a8978caf2b464c1e490dcaadb248c49a891f25ce5c0cab64e8b9d160d0c49557938ed2245aab6c1c327053a2e74589210cbe4554ab693772e0645ac8e4556d82c6455449184471d16248432f956d070e24cc0b2902b01ba02f4a6d8917125a11d43d0967909ee130cbc993832f2a247c0e1893512065e3cba989292f0a246abcac5c50c16146c48d579392665c0c09c916b2906246c305859f2f023b3c8384e8baada455449181611d1624d489381bb079202cc9c1916303665c0c32f8967088e04e48b5859eaf2324b481890878e4a4d42745d56d22aa0e1c815891b1d165c0c28d9086a9b70374a6d8916a10f19a48e44e8b9266468c9608917125a247c8dac9032be955b6334956ca4f3248c09c9376aadb4554491838702c240ac48d891708ea4524ab6893524f2111c9b352799266245c4cc87a30f3649e48da8e8b0ed2428c94c84c5124206ec1e49162a36b205c40783450a9e15448da556d870e24cc48d891708ea45240b08165205655b44cc879b24f2421c1a2854f222a1544305978d9d9e167a843c99908ea24cc84a876925865dfc305556d922e11d42239366ab6b5c0c9c1578f925a240ca6b51b58b3e434cb934e8ba69e4de47869652a96b2484964c1b503764b2448f518d8eee45d28aad1551235467e49095392725426e8aa891aa8c7518c499564786da4e52b83c92d27f64dcc11f89290efa245a8aac6630a3645541c7838712665c1c4828935122224b433196472136146c15393fb2056245c3be9093233e24a406e860b047e4dcc8e18345068e16cc2ce923f27aa3e9431c92831241467e1c389332e0e591c28d88b3095e16cc9b6509b8a36246433191558b6647226facdf522c54b9e48f89352aca46a40e193d4aacb5b3c94bc9351cd60f1492f5647870e40acb23937920ca0d1494b57758f464a62b67c91f1f9a528c9c0529782ca0584bbf85b30cc60e1c4999707122224b44828935071e0d1c1a183db07c2472491f892b12323e94b38935301ba4f548d496f91fae392c8dd929722dd591e1c389332e0e2444496890f120a24d40b08165071a484c407881729de591c1a18381068e0d141ed892b21be3dbc33185b32efe41c4b67945f25d6248491494df2ee9591e1a2816502c25dfc3319647068e54c2b23c38712665c1c488892d2c8e246415389050cc65c0c40b880f071e05949a99777125a0a9c1a383db1fae517cab256478cca5e0e1a38343068a48fca62c44712553f467e8894527813d2e2ca8f4b0b3d5c1e1a2902b070e24ccb8391751236205c9fe94c5123e198c0b081650b665e0c836964725cd5e0e0b2891b02c25dfc2d983872f065c1eb8394c5123e0f6c3318387126605840b1838f02ca40ac48b91550ed25d8c3b88777125224b484d9677233e463448d85c1206a2464a5a84751256460411b82a52b8e4dcc7d28e4b296e458a8c6c933231a245aa5ac91908ea52d48a489212a72458a84dc3872e0e40aca628161233e45bc8c7891aa33f0e1c4999707205645544948777125a08fcbb18663233d5c1e331838712665c1c48b877d2ec61ddc494892d047e426c8cfd19f07c24d5a84dc92d047e53141ed8663070e24cc0b08165071a40ac86c916f20ca462484d94bb1d16246a84dc3e126ad3a2e40b880f242608fc1c08347068a3a2c91485b32efe517ab83c663070e24ccb83919f122e0e1c4998777125a0f8484d570782c25c1c49a83db0cc60e1c1c78165236a458c7258917070e24cc3be97630eee24a4496823f07c24dca8dac9330ce2245c3b487710eee463449691b52f1d5c1ea62891f07b6198c1c3893302c20e3c0b2838d2e0e56d4ab689170302421c3b487710eee24b48c6978f206a16cc48d578f923211d4a5a83431255421e91491631d16392c200518d8efa24a43bb892d047e1dc4bb187692356424c8c6908721ae11d46fa963d22c555b648f956d22dd56d6a62891f0cc60e1c499902b20ca462cada921312525e3c48b5707a98a247c331838712660584815970712525e348c59213122e5e3ebb18777125a08fcbc794bb07020f847ec578f87c2424abc6c91f2ada3f32b83c9330efa245aa62c3872056531449489172cda246aadad5b512655e2678f93daa31b24b448c82a726b2392c8c652e78b665dfc1a3859cad9f16ccbbf88410b395e1e48c823f054e0be47259358af1720748c454c5a98a16cc48d54c5a98a198c1c389330d525e2c49697870eee245abc3c3870cc61aa49479786af175314bc5928f0cea07ac1ed866b02c2458c4908387126640acb67891725ce496416e9788ad9f245c49a86632d9e51ac82b9706ad9f198c1c782bf238646ec054891908ea4f0c86b9788ae0f435c1539706a98b198ca62891aaf17246c1c3866307b605841c78165071a5e2c33585b30d515e2ebc586750b661aa2bc5c933233e5e2a7b0cf61126d392e72c8e4b2d9d5e2e914916312420d142d9977f2f16047c1a3859caf1724d4bb291bb23922462a62c5b3206552eeb8194baa33f5dc48cf94c4af130e1c499970321265e1e8b597831235477e35493d92e0607aaa9ad1bb26a550e69119334a97b24cc43d8905214d) (q (ReplayFast.packedGroup 6 0x5f8eb6a9372afc324b469e95372dc552a6a548b20afbf31ccbeecc8d2dc75e74b71560da8625832bedcf9515da52c4929979d165a2d0c5ac910917522f0c8798fff200e40445948b3f16aa405c5d28bbf26564c349798c6312422fe4a48932526623e048028c6125ee31e4a148c9124ea32bca158faf26523e0c64696e399565b8abecc921029a5f5e490809b22c5483e907891aa3fb486caf6891eab0b248c8329049212a536c9ba50d3a1a6266c2ce4ff19fe2247a7cfc98708014bf67d192fd1f3e5a844904f9f9f464bf47cf94f516c53e8e7ca8b351f455bce90b8b36a96352c4b79891ca4a7494c494958523fa24aa97ecb5d25f95f56293886b26b5505649691c328d53e565768f949fc33ffc803900915865244998517d808a45f4a2e934aa11f247428d908eaafb5e7448e94b1176a2d5480d8ba9178643cc88592f318c651246308f81264a50a499590192af9578e48b8f5b23c61d948d351fda3fa578c48a4de5a69a37e47ac4e1f925624b48528c9d28a2387c6f28f5b1fc23dcca0a82d705a95f4eab391fb012a3d62be8c615269d4e6e8c8939aa71f3d5c9c74f6b9ed624e2be5d7cb1eee52b2be7cddd1aee35d4a5088190d5a588abe6d67d28195ad64958cb52c325ad2782cf051eb53d3e947866b24813d4e7a98f4f24055f2e6bb944711a2235c81d57c9a0ce08ec495844723ad5f1e49085c52532197c86e57c5ac564e8a84cc0dd054e4262be1c91b0a6a16c49b757afaf5e4fdaac3cff700363e3aac5d79d2f6a32b498b932d18f243bc6bf8ddd2b16512498a8c831952561c6398c92af8334b48528d2eaf7f135c4905125923e24842e293bb123615bc84e912520e63ce49b557bd872a4dfabddcf5723ad5ee6884901b2f6f2d8ca7a8b54af6b31f464a8c971906561c63b56ada6363fec6a196acaf6702848e18f59072a40f2bd8cddd1a863504a0696ab27ee3e2cbd7d2671b614b6696c91a6af5b037496c94c6adf7245c3ba96faaf57246c40f85b70a36416abd4c48d234945fe7d5917eaf4f052c490529f81124a7abd2cf711eb15e8e1a1892aaf430cf41a08f5caf3f39ac7318ff5281a52b46ee56b5af3a3e0c6718c932dde32a4652931525ea5ad2bceccdb20ce3362bcdc9232cde4f52b4ad6951f8d5c967aa8f5127895cc6b8197312e495e6632e8669124224641e49656af2f246c28d8f4b24715e162d986a8ac674ddc0f585b3251e1aa2915d06510f645b2809c6630cba404a814c5b32ba55a6e9b6969b2d315d4e0b9947b1fb5574e32c95d2ac0303dc48a572d86d20fc41e1517f88ea43b2b6bc91f11063bac77296d6a9d353a4a7f8f5aaf03419490988a526f55dd648c93672eea4522b0ad3671dea598a9dbcfbd123d5b662148916ac5b5c0c2dd9376af1b31cc98a8c9319513ed67da891a9d17484c45793c8a1c745249b380a921c55606ac08922aa23070ca88550192422fdcb509500aecf24643d09766a2ab4ebc4d193b8a8f7246ca3d902b070e058c8aa8e8b12325e34499892329b6245c06e892d2c5a46d44908165207e5b641a28903126a146c9c1928f0386247c82585c50c161204b0e93db102e4edc2549614a76f24cc40b8915122e469c9db94330a9224a4b2a9780a7b7248448f85c52e6e5e22b0ec1c32c3a247ab9bc91f1e4e5cdabc4c921213a5e24adb56d99d1624648aa89232f1a0e1c49994db28f640ac48b80dd125a58b48da892127fa429ca4d851b27064a3c84e96d920961714441860b2b6e4f6c240917eadb3058c8aa89231d162464bc683871266536c815962d27064a3c28d949b27fa51ec48b80dd125a46d44908165123e070c49a96d9068a5cb42f6846b090258c4b0095b6ae5b245cb368929293645d4499860b26be44542a8972d2dbd5c9eb3b934ea8f740ac1c391551d162464bc68923122e0374496962d236a197449051b5924624cc9609383123e06ec8da8934a96b46eca5a562da2aa248cbc681db2e063a2c48c8917070e24cca6d816102c605941c6902b027245ac8de891b125240fc48a962d212a4de4b43907d2caa24d48328f432aca51ecb939781ab8e3e9402e97811255571e48a95c7269624ac0fa9622ac5b3a2c48c915512465e341c3893329b6246c48b970322d604e40ed80dd125a05840b1838f02ca0e3440788172c5a240c49a97270cba17d4490971726be0f248b180af23763f4c7099764ae4f0d1ca2f9726ac5b0e1c499915512463a2c48c978d29b65c0c8b5891b02ca058c1c6816103b6205c81590a72c5a4dbc1c783472ea55cb67d2899b2e595d4e48b80dd125a46e449994db214e246c40b880f027245ac0ed97032ea640a432e945ea053248481485f5209a0284a5ac3cf22c540a6490891b1266205c407970322d646f449481392a621674ae392eb125648a4b8b83cf126a40a48265753923624cc40b880f027245ac0ed970329b621ec49a947b2dbe5c9eb93859ca8f721ec49a865d12420f241b6962eac5b1534af0962d234d5e367458919070e24ccbc691ab122d5e36bc68e8b22aa0e1c0b0816302ca40ac48d970312665dfca3d891b26ea248c09c977f2e0624ccba990a7293656c4a5a575392364dd449181392efe5c0c48c89332ea64de440b8821125256c449081bb25c224d4481892d054e48aaad8c9190cba434ca2f8fa5133656c2ba9c9231236) (ReplayFast.packedGroup 6 0x3bdc24d96cb21f250cc8d390651252151487095f2aff7246c49a81c3123e06ec4908933125a1c94240846b2b4a3c5c9d58775095624a487c90652e0257ca78bc1c3123e3c6478b55a5925a3d6cad28765275555564969501120e244c49191ad126a06ec32e8920ab4b070c48f8f5b23c65692a80d501235a12042359555126a46a4bfd93d89e2f3c5c89157fb837624840e1891f0b8a46a44968725090211acbfd8ef70eca126cbf657fb8386247cbfd93a9234253b48915501a35a120423586630cba248c49081bb2aaa24d2abec889248d5fd678b97f4afdb52cc92357f59e324f4289bd36b095247e28d6d1ad126644dc818890f26e944de89b97f526ea3eac23a9137054e5fd48a988472fda5d2448d57eda26e5fd43319374a2cf16dc8b351ada35a44dcbf68fa5212e211cabe80dd124648fc48d557da35a5fb47d29097108e490c48d5253a4a655f2b5ad2532d6952c6a589500addf494cb77501195da4042bced79d2d1d5adebce96b6ab9f52c4ae75409af3a5022a22d2532f3a5112ab9d79d2ae55126bce9448aa8f5e74aa3560395da494cbce9602a643494ca588aed26414c7ea588aed24a64c7a887d4b115da443a98cd4b115da4c6297fcaed25fd4be657692f8a01f2bb48074f9195da3e4280fd79d203d48b6576922ca00b2bb48024f7da4a63df2939d25329622bb49394f7fa4a63dfa997d79d265d3fe6a588aed1ff13e0e9298f82a4df52c4576926ea80f5e74a03526995da49a2993caed29624c9a87bd4b115da43da983d253260d49d6a589274a5fb4bf4a5892eea01752c497e900ab02352c45d2580fa4a63182c06d79d19bd3e8e7d18b5c9f2b3e54597580b9f462d7ac04d4b1175148dea588baca45f494c631513fa4a63192c01d79d19c155aebce8ce2ac5b3e5459651ada26e198c49180dd26e95fb689b8fab08ea0a9c8a980dd12465fb48d689a9121224d41e489210cae4f54a21979b078a4d4c72f90312c5a211c48d851b0b3a4a042b786392ad6438496d937b1cda410c6fd96cea1c340ac1c393b0ac5b3eac23a82a722a6037449183c91242195c9ea94432f364d4c48d891f078a397c1ed92db26f60d34bb0904324264dc4a519464a35b44dc8d688472fea58b2aa7c9350136247c48d8fab20f64764426954f095212bc8ea87e10a9a41cc77b93891ee658e40fa90e0ac5b3e949ba962d0cc640cc8b481eaa35b44dc23a8fab054e454cbfac0dd1246198c2dd9034a26f24b489b8933121a11ac3bb94b3277a207448d5137925a44dcbfa9097108e3e94bf691ad3006244c483893507924e0c490865d22d1464663586c918d1600e240846b238a600c49a83c9232224828d6c92d226e5fd44238fa52fda247c8d68913120e24d41e49383124219748b45805992231cc7eeccaf2fb946b64968725090211acc0191ad126a0e5c1b793dcafeb5fd4491545da8ba4382c01c92d120e555289bc92d226e244c1be9382ae0340ac1c3908ea26f5fb4240846b2aaa24d41e48921226e5c04c0191c523231974423892d0e4a11ac48d851b0b2a167421b843d0ade1584aa784af082e414c8c88fdcb0073eac23a9803125a5fb423584812aaa24d41e48921226e17148c9872526a6397c23d89151236601477b87971ee6126c3b295e32866414ca598417084624a43d687b1227e24e48be84d5245e049c9c15805925a5fb423584811f5611d4c019555126a0f24490913723264d4c39291a11eb6135c91790e8ae03248c32b9700a26f5fb423584811f5611d4c0191532aaa24d449683c912421c948d693531cbe11ec48f8397226e4f74c028ef71ee61d9482994c70f5a1ec491b8847238a601c48d580184fe6002c03c65d082e108c28d96370b3948de48d8915084a24a491b917cb00b24b439293512f221dd43bd8929065645b289bc92d226e248ac01c3df2fd95ef613c97bcabe757cc96d522f879248babdfcaab29225efa782cf171e0946b649691ad214a3d6c3b29052a30b24546fc9184b00307c486a57ff886e483aaaac92d0e4a5554ab757fd8eca3bdaba4cfa5212e48faaaacef72fef1d94a6b57ed88ea3eacbf697f7125a0a9caaa80dd068e454c0f58fa50cc645a2aaad7f7125a0a9cbf684751f560d1caaa89091352243c1f18933070a5d247d28663212e48fc48d5749926a0a9c9a997b31242195cbcd93d5207a19ac8e18e4b2e915556bf686630b7640cabf4c1ff1f4d5ece49a809b2f655fdebf697f7226e03741be81eaafef11acbfb8ef70eca5fb448984812fd2522c852836f27295fdebf684751f565fdcaaa80dd054e07ac1a391531f4a198c8b45555afda5fdc4898725090211ac9d491a126a255bcbfd90a51eb61ddc49a903d272a3dd478c893307260e541cb891f245e4714ae995c307060e148dd8f5922c64f8c0ad9554aff74ea48d08f171eb55fe67268fa6afef5fb489bc663226d5fd63319136a45f248432b922eaab75c0caad57f398fa4c24bc6579181ba536cbc857f1a14a40f2928d25112355fbe73883e2ae8f51ecb5f9746aadf55bc49657ed86fa4e0abf5ce071c1248a2b1ccf732c720e148dd57e9925a241ca6b556f920e55baac8d59112414676157919cafcf07ac9ba97031216510c354578daf3a31f463c8c97195a4c5c7d7968f28923384ba5978ca5a74b4c48d52dda5ba4102bf2d1af27a5))))) (q (q (q (ReplayFast.packedGroup 6 0x198c8d69843124546b68d689232f6624149248932a35b248c33191ad3087246c2d99032a35b409c9199555054e0cf449197b3242636bc23a8ac508f649244998d9d12225034b3e91ad235e1a4cc218e1512422fdcb50866b0cde19b448f8bd112362cd492884a90846105c2128a87153652ac4948c851ffe0c9c190900729523d74808962d2b0e2ca45a18dd7167e2d6480292f7185e3e8c80e923720164ffc9838b55203660245e490f5221a4c1489f94032f660c9c69f90f1068e0d141a18cb524a651ecc254e15a4260f241b48e152171610e90984af24a146b6491866327aa16cc48d4e15a0ca4122bd9c9230cc65eca84dd09b12595ece48d97b31c2a24b29e0cf81301e31e4c1b566fb062167270ac92308f63eac1a3834506820d0c19e97490a3616cc81993d50b3a242c48891af12663b144948e152cde18e4870937a9c2b24d449083c9303e5fac08f8fd11c2a48a2762c9350a361674390905b2abe20644088ec528be4bac7af89211eae0f24c0f92292fd648ec70a90e127820f8c35890d727195ff6496907b29ae5ff49d4509b8eea58eaa7ad811202e40645b194f5285160e649091bb30715ecebd989230cc6246c2d99032b08f561ca5657b392460a9caaa97b31266241449a8663123636bc6ce9027246650346bf90ef1bba244423d891508ea3eac1a3834506820d0cba48cb53026454c28d85b301b603542ce93d5235e611c11f9255309640ac84d83db235a4ec4490923b013e47749148fa7023e046c91197a0b0973eac23d82a7067a248c331974908ea604c28d85b327aa612c59a823f235e2a6c2ce8b6321e234fc4998c2f158a2454240846b07c60f24a218921123e2f44b509281308615bca54900720e240449c0936d2caa2ca4a5184af26962cfcc228bb50bfe05749bc90651f99612ebbc902b213602848d68920a69724548c2934b03e261267ac91c304ea4dcac23c9230a3649544945845ac5a2d0cc059103246e2d6488498091792402c87a930f260e2d5480b9811178a43cc9859305227e2fdc88592f3245e31f4984891529623e04c078c792f1a325ca2898371eb64ca47b99821285649d4a1492f7200a4cc46eb8aa91ed6596413d945cb087509c55497bf1eb6608454d8ffeb08324d449083c9068a0d1cc1f97eb02a648a4972811f1c2638ec85b8fa5278160fe1a089352f4260f61d2925e9fef24547c78ff7001e005449b58379f06324cb77983b995e60eaac3d5871229521648f94851eb55ece49186632f6560ee7d796e2af3726d49ea57b39246246c2d993d52f662484bcd983b070e0d14c1b583b924616cc28d8347068a1674940856f24d65bd41e157b3854e248c23a8fab235e26d449a884b07925d241f19813070a5ecab23d7772c8d60e69728e1127c560de28d89232cde60cc9d890e111564deab57cd432d5d60ce2f39832b06b0db482458338bd618e48d698319336167ac17d7bf1eb555f6abe891eb05b0cac499582ba5ea60328fcd2471e8647e2c14cff9191945466bf932b264a3e04c078c73191a32acb7096e3204a600c6ee956b263635dc6ba8d4322a23eb4a618d4128523fec93a980d285658349948f7eaf9b5f349195827a1e64c4c5e88bbf242e604497b940f202d3f7688597dfa5e648baa70cb4d29c22d2a926c92919064934bef5541b01e405c7c098112a813dae555927715515f7e64897dea34b10948d2926b20b6469c7a886cf092612647b555ddabba4f9abf9d2f31f0248bcc0797f2a88b51147c1974b19263f72c0bcb4d16960484c0b5347a02e6042a76d10b264a4bcc7c0922f29d960564948425302a4d1ac12d33120094b5628a92d4b0475f6c823cb4d208e2d2ac10ca85093e2a1aa2cd45927c1607e92f981d87263d72c0dcf81301d60664b89390b02f046c49b58159e16469a924d5ef2491604e8c1896326a54bbe13f81f126a95a3e48d891f1696530c2bb853b256648e479cc4a91e724ecaa76d80f2f19468656289212a9e034c04b9182afdb19f4966570fac5a2d0cc059103246e2f1c87a8fff200e40445948b3f16b64424c048bc321e64c2c982913f16aa405cc088bbf26564c34979922f18fa325497e930f260e500c48a9331200a4bdcae78f81301e31e46488caf1f5e5b8c6468c731f0647ecb8790f6aa9f58b45a1980b220648dc7ff900720222ca459f8b5b221260245e4900b21ea4c3c9838c85125224845fc9491221a4cc49829005227e4bdca01940f280a405cc088bc521e6442c979922f18fa5e3464a980f195a3e0498b93252f3a4cacc018bc1262a49d4654942919222d2c63b812123f545c6bdf8aa8ac7350a493a4fd19fa224527ead10b192a4bcc9178c7ca35b167431c93b0aff7247c8f1888d248d4e6649491a71e164e62936d26d21de5aaaaaac4751f565554bfd91ad01ba0a9c84c91531f4a211c8b3891aaafb3d6c8f1957ca35b5fec8d68923235e3f544d493d49fab248c8d785bb1fa95fee23d89151f5611d4aaa846b090246b42f885f32ff6037415391530cba24840da9359123e067c1f19639037624d44238fa52c6a178c48d97ab0b6e24a48ee91712a9e241c8f4554fa3d23d6c77b954f1e36475abfdc663124554066bb8ddcab4b569478b93aaaaab246caaa892d2a02244c49191ad120e24d40e1891f037624842e2928f121a24cc23597fb0f9e) (q (ReplayFast.packedGroup 6 0x246c09c916b2e0622bc435907d2f2e14ec4cd945e9c2b24d409c916b2e06435c496834706da0f7c1f091692c8a41249ca95c3086e10f42b09065072e429448f93ab22ca1c6c907867f1c294f1e49a892107924ec482fc93506820cf4c0f57d3ac5a2d0cc059103246e2f1c97e90f5261e4c1c6428ac5053e0ab48fe8fff200e40445948b3f16b64424c048bc321e64c2c982913f280624a41578cb5125a5f0469e8fab12422fe4a4896c322164cc47b9956725e640147ad8c7b245e4bdca288c9518ee503ca028cad1922405c98b8ca9302255ac98a8bbf30064cac98d979d264a350c7c0980f18e6323465292f5301a3fec6a08fad1b3e36bca064f399b624fda959c91f0b8a246cb8184751f563e94a988f4b109248e483992b31e7256c26f1cc7d192a31e46488caf265a5e34b718c9d191a378cbe98c72a1770e5485d937eaff324a413c97f922d937fe8d5978eaec75d8c3bb916ca1f3392c9994ec588ea3eacbd991f922d604e41a39531230645a421e84372c8a0f841ef836d067a0d04b81905d055a435c84c892d090211acae18ec526ea4a3c87c89351bfe247c496978f22664decb5f871b20ca46ec49085610b8a49469078e158922491a6ffd5552f66409c84c90d723f20f848b58139068e59148b48437087a11d47d59531230611ac24082ad06820cf41b683df1d8a43e47fa893526ea30c449695c31aea36bc59a891b2e0641745b1813702760a7c8fe97c11a7a35fc562847b2b0252a449096a1250215bc9358929190a5e3c6ff89151b3e57ccb5f940d073a061c7b58f5915363774bd08bd11bab4614b8780f7176943e69ba892d2b8645acb81848108d6560c9f4891f12421584891d28f125a569438d920f09a2124489190f91e0a3d9a762c92d2b86246cb81916b20ba0774ac88935288a3b12ac8d59112593b1648f892d272a4124c0f90a51c924194c1c93ab0cd6171438d92472382124490a51f9a1ae426449695552f661204235847b1f5647e47628dd5126a58c4b96d0d7125a41ec84d8929016202ecb964e3bb01a5a0e98d8ffb2d055cb61f083df06560ab414f90d7125a24549c1937b2d7e570c94790651eb24eac83383811cf25e8400b8fd11c0e38249c993e7030a247c2e2849d248d375676290d721325ecc240846b1baa24a4195972c9bab24b43ba87212b4a4e0ab96d55507c20d0476291f901765ecc14f82ad21ae426423d848108d63eac48d851b2e5958c64819630a7634f8c7089162ae5b24b448a93832b864a3c0e181bb2b4a247c49090670e4217141c089292e5a0fc486f827926f63d64b0e93db002e21ac7e880f727613b1686b9099125a12042358ec5126a242ca6783e12b85605e7e9936e9d8b5ecc8fc81df016202ec15782ad053e4264496848108d611ec7d58347068a0d0419e83df07c2570c48d851b0b66167476295919216535a762c91b0b6624b4ae19249122a607ca228ec52b22247c49491650cd6574c488937b2d7e41947ac9247002e12747e88e0927cd5116496839722b24dec8528911291547e68fc9376af7358b45a1980b1ffe401c8088b29167e2d6c80e9237178e43d4bdc9809178643cc9859305227e3e4497c901930222efc995930d25e648bc63e8c95264a3e04c078c79192232bc98b956b25fa4c3c9839403265a49d4a159329288a3e0cb778cab262a600c98d8d431f5a35047fd980d2c1a3dfc98f8c6b18d20824c0b50ad990a58b45a1980b1ffe401c8088b29167e2d6c80e9237178e43d41a28b63221260245e190f326164c1489f9331200a4bdca07901730222efc995930d25e648bc63e8c9518f2324465793172ad64bf4987930728064cb469e945d2b0e4be493a942b265251147c196ef19564c54c01931b1a863eb46a090ad1ff551761a08c8512525e84a56948d1bba31ccc21cc8d2fc158d6b168b4330163ffc803901116522cfc5ad901d246e2f1c87a910930122f0c879930b260a44fc998900525ee503c80b9811177e4cac98692f3245e31f464a8c79192232bc98b956b2b0e4be493a942b26523e0cb778cab262a600cb2890adb01a583498f8b4d023e2d2a8fcd099125a435caaa97b3090211ac924891b0b6647e494786a91222242c49a90ad0376247c49097012b864decad283f1235b419c1c051f983d65ecabfec92d12165ff2892c91f12421714adb9125095247e284cd7b308f6245423a848108d63eac15380dd2132454c9ac91ad1236146cb1a89333086197449092e126ee5c0c09b91bd125208fc8ee938b06ee24a404b809b1f4e3884723908d237651746ea8e3b2295610ebd982a701ba3eac23a91531f4a610c1a39168b0875ecc8d680dd26ed58d648d851b054e03748a98fa526b258d4c21865d1242026c97090431c2a5c0c82e9013126a0d1c1bc9251216e4d5c9c5907b20be416c8de955f10324dd48b68f41251e4f1a82fc09b12523e9c72391bb070a5172928c91b0a365c0c82e80dd054e0d1c1bc90b726ae4e2c3e887d323ae413c7ab925120be416a928c9291f4e07d472390d5a1aa46ea70ac0dd26ed610ec21834722d1610e06e9376a35b3eac23a82a72f6603748a9866312360d1cba45467a8ce480abd9c9232f6646b4c218663206616cc48d5843925a24449248932a35b46b44918663123616cc81951ada35a24d4bd98923120a492449951ad9246) (ReplayFast.packedGroup 6 0x4044bd98ec5153658d40da891f24364cc4802900d179e2fe4aaa90272b223fd4235848121324fd4bfe8d9f03be30c48fc892d2f8235fc23d83e328f62ed4bbe8daf068650341a28cb516c6246c90b92f716822cd4856940f2a815df648f892d20f61dd484d879723c650cc48d53f5926a5646bd996350386247c0dd89210b8a4a3c8fc9099125a555423d891508ea12042358fab0cba56448c993f524260cac48d89290a36416c212977d2bc54fd61f283eb125a0e041ed976320ce4decad287972c395646bd99635037624840e1891f23f20f8cb80891aaffb24b43bb978eaa776044a9d980eac6b58d484c892d2aaa11ec48a848108d64e0c48597fd2b22419c39087772b8624a41c2832b0cc65d8c1c097f91cf20f6c48d97a10b6660e433893f4ac6b4e0c3319383126a47e484c892d08ea12047d592492c6a456448f85c50cd6246c2d98e152e02574c9a9891126f60f8c8329795248e135c8f15159ac6a4e0c9248935213224b41cb891b0b664564ae9970112224dea8acd7b3270611ec48a909923f2492448d851b126a0e5c76280d3090211ac7d59159078e0f6c23a8fab26f60f0c92a892904fe09e47ac95c926a63e94b9a5159a706492448d85b30a3624b449a83972ec6417c8ac9049288a38941af902b28f65a9c085810d1c0a383c8469816ac6b4e0c49a89210792417c48d83450b66146c49a8921079247e4425859d023e48a491d90e107c53b168fc8ec51f5611d48a993771236385632e83472e913b1676297b31242426470a8935125a4ddc4859633123538560dd81eaa3f312042359099125a5554bd990271afe11d4562847b21ae0a7c15682af23fa32d48fc85f50be2178c5da8e152e0604e482e8b630cc619746d78c312c6a076c0588a9b278e41ecb18909b1b3e3214af28ff5281a5f4cc1383e12b855f4e86b892d20f6426cbe98914af970e7c13c916cafa724841bc83df2ff2458cbcec1551eb1579686b846b125a120483d909b1252248482e83c922c6579486b892d068e0f84ae1972cabcb0e5c0aa95e522d937febdc940cac6b11ac24097b32c6a4a3c8fc85e32aaa385409c865d124206d40dd89352afa514484c892d20f6246c48f9217204e3fd45e781b917f2198c6188daf166a2d8c09b813b0bea2ed41578cb5053e0ab48fe90d72f8234f46bf8475158a11ec6ff909b1b3e5034bce8a9b2fa55e76a489427200e40447ca8b433016440c91b8bc721ea4434982913f16522cfc5ad910930122f0c879910b25e648bc63e8c85192a32b498b892925fa44149839309280a245402b91fb18ee3244654931530065e746ee8d771aea0d8c7fb8a9b2f7158d68fc866326e9609e49697c117f24bf459a89212922509c80390111f2a2d0cc059103246e2f1c8829307179e43d48869305227e500c99890051236247c90b8b29167e2d6c88498091786609c88592f3245e31f464a932d25ee503c80b9811177e4cac9928f81301e31e46488caf262e55aca038d3d2266535c38d87272c6a5f2c6ee97db2ae62d345a5948f28a2159490786892af95cb6496907b123e246c89994d70e361c9c46f88d3119e55f48e092470a6a14e4248962b241e4e8c21b8e9d216d4f1e490893507920db482f9049072a60e270ad1f90cba38548fc90d7213224b4aaa97b308f612042358fab1242198c9e381bb126a58c4b9653c7a3f2198c9c14e15a3f23b163319376a3f30abc65a829f055a47f486b848108d6426449697c11a7a5554bd990271afe11d4562847b1f5647e4b81813922d604ec09b8b6320ba246c59a8ec503b6078405d80b1153630c45548fff2662401c8029011201a3e545a28b3f30162d6c8819109246e60248058bc91c2a41ecb18909b1b3e32149e38ff530625ffc2b685612d422d5480b9811178a4c449879307269651ec1c190e12e0236bc5da98330c8a190c320891f17a25034c1394b117ee4c2c7c0910b260a603c979913f245e500c63e8c79192a32449968caf262e55aca03984b20ca0e7c84f8f592cb2403ca14927528564ca4c1b8f832f3e5bbca5490b8b097247c496976322ee44ccb3b871b30954d2e09c916b306215842b693c721ae24b483d909b190a24a4b81905d23fa5f0469e95c326f65afc89990651eb21c6c393934b123e17143409250a69704e45b18a9b1ffe401c8088f9515524cc4802900d168a602c8819237166a2cfc5ad910930122f2480596a116aa405cc088bc526224c3c9839659201e50a493a8bc126264c2c982913f2806409c7fa8d9f1b5e5034b81916b20ba4decc1885711afe0e74aa450b9a63e32acb069315301a600cb28584ba34e46867b392ccaa932cd448a834706da0f7cbd091691aea056400b86f71bba06cc7e893e7193e2fdc07b818917a2494abffc9212ffe0f74aa490e0afff248486b892d20f6426c6cf905d16c60abc65a829f055a47f4be08d3d1afe570cb5f913329ae3d646d7940d2ffe056c0aa97cb123e2f3c6ee92172342327c37b86f50b295ffe1ef9162b08748bc7c08c77301e32446398caf308560c6b8198312c894f1e86b970322d641749e383e112365c0c8b5905d125a570c9bd913329ae41941cb871b0e4e237c48f85c5068e470492391690a6a1244bff53c792420f249d89163247643849bd83932f413856bd991f91d8a02c40ed9099090211ac70a93c6af2f))) (q (ReplayFast.packedGroup 6 0x4264b668dd5068632d41bc836d068e198c6188daf0bc62cd456289212922509c803901112365e5c48f921716522cfc90d8bcf17f20f8ca3d8bb5070a5ff46cf892d20f65c0c8b5905d16c604dc09d97c1204e35fc9ba80d315364cc480292f7281e405cc088bbf26564c947c0980f1c2a24a4bfc90ad307246eca0697a126a63fd402b839324465d8c99a94d72e5a14f446f96cb1ded385670a892c9bab45ac6ea81db068e54c48a9579788ea2b144909491284e401c8088bf908d61204aaa97b3213247e4b6683e328f62ed41c283832ffa367c496907b27ea2cd448d970322d6417409c8b63026e04ecbe090271afe11ec48a8fab036a37543318daf068630c49ba833d06da0de465a80d329522a6c5948b3f2f2e24a4bfc983925ca46ecbd0815526a60e747ac80571eea488c7ad9335304205f4088933117a224dc80292f7281e405cc088bbf26564c947c0980f215a50347fa82c908015e5e19e8921036a246c49684252abe426c96c94a31dee188cb3b8f73223260e49e3c39d2f41375649083e3070a5ff4b81916b20ba04e4c1890e124763b3c91492e506f215dc93597f8a567197495956cd926a4fd4b8197b322d6417409c91f908f611d47d596cd0792248432e98310ade159c93589291baa070c9e34dd5926a5b341e38fab08f624548fc95552f664fd48b583c9124204e432e98310ade5c0c2b3926b125260048fe905d090211ac84c892d2f8234f423a891b123e485c09c893507922484b808bcf122a24a4c00916b0cba60c42b3856f2d420f1c59a8b63026e04ecb818ac5068e0de4a988daf22a64d4c06981e1153630c46ea90712f2e595491c962303ea39046f24dd5990a24a48139233126a24546cf937b2ff250341c98f6b1eb259f46ea97a0a78f2454c0089350792248409c916b0cba60c42b3856f126a0e5c1e489210cba0f141e3891b22d60d1c1a0836d07b654c49ee937b07864d4c83882791c9641f47ac94a31bf6065ab66c9352f664fd409c916b23f211ec48a84751f565b344949801278e197471981db03864acc8a94e33af664fd48fc8fab08f62454b66892930024f1c49a891b06da41241cb891f2e020f8a9e3c935124206ec9e356cd923604e48b5970320b6206440896cd0cba4274c1856cd926a24840dd83e3070a4f1a9fac46b213224b424093f520f65b3471983db288a58d4235955521323b14bd9892d09024fd483d96cd1c6606845fb91932d42409cac88ff52ffa367c0ef8c31251e2a6c0698d3d1afe11d4562847b2b864dec9e496bf29ae36bc19e8343281a0d141a08cb516c65df44948c8504fe246c7b592ff123e1714abe8f750f2e50448998e1b23594bfea13900720223e547d19103246e402c48a8187295206141ce8bd116522a147ae93ff168a2cd4ac3930716b24bfc59f932722122d549949809202e2f24c0890f5178a2f0488690f326564c148859325227e4bcc7c09403245e603c63e8c791f0632546488c8d265a32bc65596e1262e600cab593012ca2603497a960d194a4c7c64e8bb51cb603dcba3577daaaa5ecc9fa9099125a12042358ec52c6a570c1a0834520f65b3419e928f2b2238cc8c997fd26f641949e293c9288a1974390909b2efa3bdc48d839d0a3610947ae92d91ede3c2c88e821507022154a50933f0d5a1b82b66c92d24260cac48d89290eea426c21293991ded38cea2291f907c638ccb80891a9c675ecc8fc955508d6120484c8ec527ea5114b1a83e320560cf4a3d8bb52d423e8c1a28b63220648dc5e38343196a5ff46cf90272b223fd46d7940d25fa0e141c181df18622a6c49697c11a7a35fc23a8ac508f6247c5e881b5123652a487a8bf70a3658b4987910d260e4c1489f8e3312523214be594031ed6509c803901116522d145ac910930122f0c879910b25e648bc63e8c95265a2cd459f94b11f02603c63c8c91195e4c5ca2e956b2b0e3e4c80292f7285249d4a159329306e3e0c6468cab2dc2600c98d8d431f5a35047fd980d25ea5834652931f28a260847ad4e3397ee5a847d18b63220648dc5e38bd121ea4434982913f25fa4c3c983891f123652a4b16892d20f62a6cbe08d3d21363bdc7b998211c663dac7ff933118f6401c802930920224034b6692f7168a2d6ca5891091f026024c078bc321e6442c979922f2f6a31dc59a942924ea50ac99498372f9d44762129399302a4cfc381911ca88b5554bd990272b223fd4235848121324fd4bfe892d20f658d4947847b122a3eac4908bf9292206d40db891f288a55040cf819d03320f3c5a583db2b864dec9e496bf212e41942f1957d248e1e5c24e8341213644cc494906704fe0e047ac8e05ad52592284bd7b31d8a58d40ef8c31179e11d45629427200e40447ca8a9b123e486c9989005201a2d14c058b59203a48dc8fc8fab26a6425c5b1910930122f2487a910d260a44fc80593ff260e11ec48a80571f4a467465a846b0902555484c892d27ea41eca2297fd1b3e4a3c06c80d31afe570c9bd93c92d7e41946d7940d068e5df44948c8504fe47ec48d94031eb231ec28d92172cb232542ca92f724d24cb45a0927516aa405cc088bc5178243cc995910b264a4bcc7c0922f301e31dc6488caf28ba005c9f3849d234e15249df5445925a0cac48d89291c2b109484d91598f2e578aaa0c475158a2484a489427200e) (q (ReplayFast.packedGroup 6 0x2fdc88295b103c202ec0588c3115524c1c9989005201a2cfc5aa901730222f14988910d260a44fca0183df2a91416e312905aab8f42740ae95c6aa9336748139233126604e48b5865d306215bc48d856720e236bca0685712d425c0c1b695492092247c832905ba47221ac9bc55499236435c49a892d2f8234f41a0833d06da60fca549049272a39a497b83a7214a3d64aa493aaab63246c499937512225264a4d95b09e2f46f449489150ade246c2b390712caa15c432e8935079218fc3228f17017602c40d9905b123e491c91c90651eee21acae38e0924bd416e0a9905a9e2f4fa448891dea3f311ac24090992f2e24cc9fa8d9d2f66555423a8ac523f21974bfe893503862f3c48f81bb17ee5874a2882af196a0a7c15691fd21ae409c919892d0eee5f0469e95a51e2e1c84a458c85068a24446d78b6318624ddca0696a1016259f47d18a9b1552440c7ff9331246e401c802900b202240349ff8f95168a4c1c5ac910930122f2487a910d260a44fca01891b242e4bdc5a08b55202e60445e290f322164bcc917978d301e3e04992932b178249d459a9428a3f311ac24090992f2e24ccbfe93f5125a1ddc9c18911291642941ef89332706244432b8777207a41948dc93bd0bf221ac1a38345123616cc407945ea7eb248484c892d2f2e24cc3bb848108d65f0469e95552f6611d4562847b1f565ff449a81bb27ea5c0c09c916b027604dc8de8b6312362cd44948c8523f2212c80980d303c22a6c6189703124224d41e49027246652446ce89331b5e0f8ca06836d205651ecb3e904930822ed4832891f179e4de490d92172e1e205c40794c2b08324d41d39840a02711d47d5915326ea404cba451f9af2e24ccaaa97b308d6120484c93f522d65c0c8de8c8512522cd448d813916c604dc09d89212ffa24d41e481bb204e48cca48892d0eee3674be08d3d08ea2b1423d90d7053e0ab415791fd196a47e406981e101622a6c61893b127c6458c91d95850bea2ed46d7940d2cfa449448f8bcf242e5c3c5a695d72d1e553c7bb8e1f2a5d449649a83c9307d561648d813922d624d41e481bb126660c42b5857720e241f482d891f20e63ddc43590df2b0a4de282dc935079260fa8fcc91b2e06248449997fd126a0f240dd892d0eee4dd4809891130621aa4a45949929364d449758ed71d864294835871b0e4e46dc907903d1eb20e9c48f53f5924224ccbfe8935079206ec496877703d64e0c488948b214a4e5481e8357237240ac1f197a12d9b02c49d85797af2e11ac84c892d09025b34aaa97b327ea5c0c8b591f92f8211d423d8fab2ffa416c32e95f9224a54d40ed9153068e54c2a9ac91522d604e4b81905d0cba60c42b7856724d654d46188c8512522cd448d813702764dd40698a9b2b5944967d5847508f62454bd991f927ea45ac09c970320ba5e5c235848121325b34bfe905b0cba60c42b7856724d654d449498012326246c48f86812e02171489296bf21ba212493b953126a556b65fb8b632d421974b81905d1a7a35fc48a98012f963dac6cf9027158a0d1c1a08343067a0db41ed9531295232d46ba8daf26f64d4c1f3839d1cbe3fd4bd091fd1eb25034ac391850132377407b91fb176a580aa9ac929300254d2afcc90b2bf1416ebcb93f523f25ecc23a8fab1242416c0ed95aca0b75554bd993f502722d8c59a8475158a2484a489427200e4044813979707923fd41e78bf908d6120484c96cd2ffa367c48d970322d6417409b813b23f224b4be08d3d1afe11ec48a8fab20b6247c5e7921b242e2ca459f8e1512526004bf380d303c22a6c6189331200a4bdca079017302237fc8dd8f59233a596465a92f924ea2f049959535264a17d47c08bb51b5e603c856940c9bff3214494902707923fd46cf89152d7e5fe4a3d823504722ed46d78ff7196a37faa9ac34706f254c4bfc9534afcf5f9c33193749c2b24b483d8e14a0b75ecc9fa813908ea2484bcb83cf08d6120484c96cd2ffa24b483d970322d641748fc847b122a3eac82d86632b024b6449498012f9646ec7ac935302aa3e949f2834707b6166c9bd811f278d4b6648d905d125a1094aaf909b1c2a4b6477b849f079a0d041ed94a326f643641ce81532f41416e490846b09024264b6697fd27ea5c0c8b5905d23f211ec48a84751f56416c49498012f9646ec9a983472a61416ebd993f5027245acc18846b213224b424096cd20f6246cb8187750e42109482d955f1032204484d94971daa3b24835973d0f2e3bdc37e8703234a6052870d62b24215e5e235848121325b34bfe8d9f2aaa5ecc9fa8b35123604e45b18137027645acb8191f9125a5f0469e90271afe11d45628fab07c640aca3d8383070a2ed497e97970cba5a84b80983121c24b547d1891f17a215bc32286411b5e0d0c881926b17ee2aac1a3833d06da32d491b8929190a4ffca139531295235d45e3900722a64d4cb1690f52022076c0f08b43221a2ca46188b591efa2cfc9829109296244fcc048f8128062f0cc0790f322164bcc91790f91fea50346ee8de32ae6397672e8c9ca1f30e5c87c8400af2f11ac24097b3213247e4b6683e3070a5ff4496907b27ea5c0c8b5905d08f6245423a8fab12425e5c6ea85e306f25cb494781db2afa539c3cb909b2ff15cb6bd9955523f24fd409c8fab08d6120423a847b122a) (ReplayFast.packedGroup 6 0x59dc86c5125a24a3baca8c5317a0f63d3298acca9262a600c65693172ad643bc6bf93f6b02b4bd47c592669e9b24d443d8f4d1cf9469648e80f9010643b2a96c8772a595ad6a238f5f2d6a3772b9ec92b196a586497a56ad8b6e57f2a71d6d729c5583698b956aa95f4c1489f5455a8aa52ba809cc7918e631ec64b8c9130773234c1d52eda5da24527f0cbf912423f848088f951686602c881923720164ffc9838c8516522cfc5ad910930122f2487a910d260a44fca018bc321e6442c979922f18fa32549969491266224a449695371a7a4014bed92f7169a404c5a556e1adc25834b565497893e3d6a77bcb632962573ca489824a78f34b469787bd0f6e24e296ccf71215b2a145439821091e3d6a6ffc6750d513b663dc87b512723b5c76c57e7882a51549ae582f955256fcc174e15a0b650a27c9ca9b1f2556b65b1892125ce19646185209926a231c904560989224d3a904c9350d024822a27d44f227d3ebe48e851b26b54cb69968faf2c1232b2a9ad29909ed3efe3be8fbe9c775b8498f8e3aaa5f2d549a352f59f065bbc6498cab194a5b8497a96adb0066034b5652739f4a435c2739152ad2346bc7ac944125c9515624c9454ad47203cb5156078f2e1e747ad53019d2a469aafbc9330ed257da7ead7db21e63f52af0c1432bc1556686b9558a89f443498256b5ac325e32b14d629277944de89b93eca00f3e8c8819237178e4bf487a930f260e58b4a13900720222ca45a28b59221260245e190f322164bcc9178c7d26122cfc5aa901730222efc99593251f02603c63c978d192e60dc994942b24ea50a497b900526622a1454384a1094652aaad8d3312b615616998900525ee50a493a8cb5185e50ac9948f8319265bbc657958519565b84ab596b53006513c98096072aba6034b4892f52e9649ca70fd6ad1f15513e7af9071289d553e410877311895a3e1c690eca24b24b4a6b889b2c8138eec01960d1c755a067fd9680ab0b4c5c812960919515a46ab5931f1ff2323c65596e12c1a600cc069690ae93394472c9358a06f248c81b913793624f4a973cbf72c5a2d0cc0589212d422d6480e9237178e43d48869305227e4b9c8088b29167e2d5480d9809178643cc88592f3245e31f464a92fd27fe4c1ca01892d2a6e34f4a588f81301e31e4c1b8c91265232bca158faf2fc249d4646942918e64bdcab39137200961063b294cea027046c09091fb308555261e78f58a247401c80856afaaee3dc4be052e79ffe4b9a9fbd6b7194a59f497a940d301a4fdc91993031b6254dcb57524d92522fdcb168b4330162484b508b59203a48dc5e390f5221a4c1489f8fff200e40445948b3f16aa406cc048bc321e6442c979922f2f6a4bf49ff93071906500ca588f81301e31e4c1b8c91265232bca158faf24ea50a497b900526622aac55484d509a2493289bcf6b26615abe7fd96af24cd6096c1292f6ab130f34ac4508f958a5f6ac21d40f202e60445df932b261a573c9799842a287047c7ae5119a23225b48a156a7aaee3db4be055c78b664f5294bc1592d5156c680295b09cc7398c94b539b92420734bce57bfac724ca2ad8d32925ee58e6b1c942aaaab4044973d00720122b14abf9330af2b4c54c01505ba00a4bda9fad3f5068624aab8ed71d12414ace5e88623179d569625794ce9e2f31ec64a57ad83fe4cd2b35d66b084a5eb28fcc5b32bf15bde491890b2ded5ece98697dea1332a14b3b8a86af2f470c9b9579d92425e7497253f5a7ea5e5c49990992f6611d4240846b1f565ff449a91f91e2e04e48b595a503b6070c9599152ab4b3c5cbd9979712664fd409c916b0cba60c42b3891b0ade41c483e9099125a1ddcb8191f908d61204bfe89352b4a416c48f85c5247214ec435962321824de438087031106186c9d58f5b1e325e5282dd797213224b449987771e2e5c0cbd9916b27ea04e432e98310ade159c48d907120fa416c23584812ffa0cf48de892908f62454b2a96871f560d1c1a095312952528c973955510d65b7a82dd05b126555568fc97b31f5611d49a98f172aaa4264496979712661ddc9fa9703027245acad881e11862034c23584812ffa24d46ce902724661974c188567123615bc8388daf281a59f4b438a9b09522a1c20b8423237a24a423d89152caa41f42b0856d2d42321459a8b63026e04ecbe08d3d158a2f4497385ff10d6225c5da909d2e1e3d14bdf939b1eb54b9e49985670ade41c432e937920ca3d0c97395c72d4d56961f1836d2056583c8244f17a7ea5ecc235848121325e5c49997fd126a3c5c0e1891f0b8a24b4b0e879703764a3c8fc87770cba569438d8727068a246c28d93db109221ac40b9623211e1c04a3d95a907c615b4bca84cf242a44da78bd0992f2e4fd448d851b125a24cc3bb93831222246ca4d85b3068a24b449989110cae1ddca4c90d3a13a434a8fcc46b09024264bcb89332ffa24d49fa892d0eee5ecc23a8fab21ae47e4b81813922d6246c32e98310ade159c2b6856120e25a1c2118f1703b6070c48f92b32246460a78bd5552f6647e409c8b6327ea5a847d19103246e2cd423a8ac5053e0ab48fe891b2f2e24cc8b5865d306215bc2b390712d0e2a6c7ff900720223e545a18b59221260245e4846b09024264bfe892d0eee12a48059703237a24a423d8c85055e32d46bf8fab1e2e)))) (q (q (ReplayFast.packedGroup 6 0x1ddca498387205646e41c681c32cce0f6c92f53ed923644c49f698571246245c48e8387123640acc1389290eee4b8c40b91b927fa5974c2d95f5123e0d1c9bb8fb92b0204dc09d81c112424274973834306da24ac8e98f310b36198428e891501065dfc6ec814502ea50e4bd052e7b0ae30c448e8917070e40acc2d95f5123e56045e88bb727da2d8c3bb891b27fa4b8c40b8b35071a55ecc138c851242409cac18ff5103a0d1cac68d7f125236741c782af053e0a9c49591fd1b5e50346ee8a9b25ce2b1485ec661088e3cc2c2dd857126a616c9f48920b0b72474c2b89352b06247c4918917070e40ac3bb90a730b606ec1e490bcb0b70f8448b891d12361ddca4983872056609c642985718622edc9fe92e3102e4fb4a618b631f462f1c97e89352b062f3c87a930f260e2cd448f92172c5a2d648848bc321e64c2ca5794032436248c494881d1b3a429c8138bf722165f7c63e8c95068e0d0c1ed892b196a36bc8e997cd1e625794330851d20a22b148a98dd9122a586402c90bd038e07248fd8c7719225adc6468c73303652c459f8b2922462a6c7ff50bda48239161b6962eab07560c49153eda4f2615e48d85b3123a245c3bb9857297a247c1f0891b29260e1c815982712524b8c40b91b9214e0e3c1c691f912425f940a193ed2bc23f6cbbf916f26de106c48a80451c8a199c8e44e45a2a6539c0148e451c9e42f29f6c91d122e1ddcc2b94bd123e246c1a291f91242050cbf2838720564ff4971881729862d8c1c6957b17a25634a9b83e1292620746bf9827190a24a48dc8d9d214e59741c78b35204e2edc61793ed27a6432447388eb1b5e539c9708ff5153650348fe8ddd30b608fc8fb978705f24f7c723953d1f4e4f2c48a841f2bb1616eb168b5930162f1c87a8bf9221a52bc8848bc321e6442cbef8c7d192a4bf49878f7d280634f49d297db09d22b12c2bc91b0b6624d448b891d12361ddca49902b070e46e41c6985712420f24c2c81bb24be5fac0a58fdab0b324d449083c9122e40ac48e838723720e3c3bb93d32df25992c2bc91d1236245c49a8777292640ac1c391b9071a44dcae9891f0386599c1ed925eb0ab3d547a8920aab5f247cad78f5eb0a738b4abb92f2a193199c8645851aeca3d62c27d3b12ec93ff67c592671ff9613626884d5259961162708594a4a31964354859d0cde58dac19d6c512415bde49196f70cea60ca85cc92322c216ec9e9944307c5612e81e8e79272960ce4d393d2adf324d448e91af2df25f64aba91c329154d2e13c83c2afff3504b058ffab04f20848c657d3a2c20f8aaf2c595134a166ab18d795280d605e7aa9202a97b40ac1c394bca12f16cc81955419f065bba798c5950b323cc484e57cf82f24dea99fc41d26bd447649181c327055f36be68934ae8f15348d34e2f923a38bc0a392dcaca3509c7ff8aab15520294af655e3abe624a29fcc91708364fe423e93f6a7f3245c20d93f92bc557c69de861f2be258a28d6d575274943e620c90f8a82324a464295671efe50c2bded7bd12654bfe909881d279146368c68932afcb06d4bf2577d9252015c0149591a446431a8f6c91f12660e7c8f6916cb03324d486f981921553b1622186b9241958d648d9433084a40463109698b0131a2434392cca46f153490a8491234d569e499880f2b4d408681190151a864c0cb05d82b2c164082857c91b2b1a511c07f8531215d50d648b841b2869564eac98380a45f419c1759350a27f24849f1976523754fe623493f6a86f50dc9fc56bba5ea3e2aae6c4252b9a5aeac01d493122d55ae90988210702576c494501da1be40747ae4e1fa04660ac70f5103874a3d7280ec32107015a06c15968128194bee8159213115e4dea938c1270701501e98d982b2dff5bfca03501fa03e49c2997d32f25f5501ea0392faa02b4cbc80a580da80e4052810d0213019602ec05901c9f473e8c881580fb016440a7cacf95168940367ca8b42ac5b58b45a1522da45a4032802d00520194bde91692f6a63b4c74c075025a04a55aa811d02330053e1e7c3913e9f0b3e14917501da03a48da881d103246d406e80d9808a2134424c045009a0124042a22c91924ee4d628bed17d1229477e8ef9374abc306d4af050e3a1c62462b0bd61712695f9ebf38916aff35fe449957fb9dd65feab4dd69b12354b7696e891ca22b153c88a5765aeca24d2918c911246148f603f923ca5ab4b5448b56adad5a246a719d29d123937fe4858dfeac13582448b4de58eee245a9bed37d12655f2ebe58932a3f319648fc519da33a2462bead7d512393e7e7cf9048ae6f3c84b9b557dab06248ab96d4c902053756833872ea30b5c0c09f5119a232247ac09d813123157ceaf989329be337c48c25709ae1224d2745d02b1d1545568aa891caee346bcbb854d9890e53627f5d02b1fd543e621c9348aa773ac4a2d52f392523214ab39804aa5f2efc59f952ea60b4bf47d19103246e2f1c88293071f2a2d0c5ac910930122f0c988910d260a44fc879910b25e648bc63e9309192a4cb4733948d295231dc5948c91167e32bcbf0901796aa323480b953b18e5378e8c0935f0eda59daa2ad45128a9397669696d51a5d5126a248e5d1bc53e067c0980f2d694b563bb935ea7ef245c8c0935f0eda478ac08d2d923f95ed664a97b51909406680c9810aa33) (q (ReplayFast.packedGroup 6 0x1bdc37e9350a96734f41a283471242579448b891b237a0d0c4959859196a2d8c3bb8b3521ae0ab49a890150dee327abe9cbf7176e0d145b189212d423e8c5e38d9d25ce49445e790f5221a246c48b891f2ba630c4a579217226e037469e8a9b0eee0d0c49583472bca111c5628437087a32d49f68b35204e4ef49b69381222e45d444184170c42186c9e3934f1b5e3bf4c1790072f9a5f4ca5991931d5a16349555251868624ac48b8777226e0374a4580d301b20d141a395e5086e111c21e8fa5123646f44949859122a24d448e949306824fb40e1938730b64104bd090df2c2e0f7c0a383210f7a1eac3d987b726a655d47b881f11eb659ec20b8045259a49449a68f69223a377c1bc9590a5cf0d0c4958345068e2484af28917123646f4c2c8915126a24743bb9493226e32d45b193ed166a409caac91d32ce20a7ca6e82ad07be34f49a891fd1b5e1bdcbe68c9f30b6247c5e792172ba630c454d9014b0b724d40e19387307d60a66d78c8518622474ac08bcf176e0d145b18b352922509c891900d1236247c90b8b29167e2d6c8848bc321e6530c5aa9347177e4cac98697df17f24c94c0d8c7919220d1c1a1892b292a603c5e390f5261652bc63e8c9525fa4c3c9839403204e0a9c15690411a7a32bc9968c85125235fc1a18cb512560d0448d814b029a5e84a2e8f59291a50340ff8c731fea323486f83a3262a4cd464f8c9d2c3214f43738f9d30124dba722c27925894edeb3f921510a24e7aad6d58d204e2edc48f95831fea56b4a065631ab0658c49db4f059f4a5792b18c91d12360d1c1a283431256616448a808326ee4a8c8e8904106ee5e848de95e5072624a47d291d30786460c14f82ad04f2489a89bc34127da246c48b8777123a248c89b949327a646bc93191cb2081498e490891d126a0f2497483e32fb20a7c7ac97652fd6498a864d4950e4e483a7c0d04103324dd2932d265123956b66ee8b351236247c5e8957b153656b2c2cc51d08865792904c91f10f6205c40795af10aa482280acc8517ee2edc97e89212d423e8c5e39105260e43d488694af280658b45ac9109178643cc88597df18fa325499690271ffe55545948b3f2962606c63c978d1922614cabb93151ed6596464692f72f7e3e0a89bd13712454c86642962d301e2f1c97e90f5261e4c1c5ac9109178643cc98594af28062fdc88597df18fa325499689291ffe448c5948b3f2962606c63c94491922614c6968d2f2aee32bc7b582d12cb20264b06910f263e3fe48fd96ef28624c8465590233056407c80a93031a894fb648d89170eee2cd48138bb7123a40ac1c3838d071e4b8cc1393fd1b3a207440b8929190a35fc9f698592a6e57d448f8bd11f025c0c2a88343125636bc2d9892318624b0488e80dd26be2a6cb3d8ff52ca25ff4a068477260a2b148914f81922e24741c3902b30b257d448f891b0eee4fb4a4992e3102e429c9fe838d068e0d141a183db12563e044908143219203740da95e129165dfc91487b511ca239c3dc936f292a4bac9eb92cca193245c48e8387123640acc138c85176e1ddc9fe92e3102e0d14a618b631f462f1c97e98592bea2f4487a930f166a0e3448f957b2c5a2d648848bc321e64c2c7be8f8117f2442c7c3940312425244a1381431b5e0d0c65a83db2b1a54dc40e8d7f12523674853838f204e248c61793d321925f94bef88eb158a458c9728c7d15363fd489180a12ace3254a068b2923fa31dc9968ddd167e4cc46488b5520b632bc9a394292c1a2efc93a932b28564c9498e932918e65bbca088cab2c613e066d7834312560d141a38917123a0e1c81598592bea2f4448f953712361ddc9f6949325c620746bf9827190a24a440b8d9d214e4ff41c7838d166a409c5db903723f2427406e8c311536522cb2887b511ca23a447387b91fea503485e8ac522464c140a195e12efe4f5c9b7949525994c16abd8b29167e56346ee834529862d8c7d18bc725fa43d4987962d16b244245e190f326163df4a5794031a7a0d0c65a892b17ee442cbef93052f4252c47b78f80b0af02c41ee9162b0b34fb448b891d070e246c815982712521ddc9718817103a429c9fe838d126a6164b81855130ae247c441834706860cf449585b30b6a16c449180dd26be59ec8d394c72916581c248849720ce1c6cab58939203a0d8421b906b1ede41c48d893a1273e3bec782585792366164b8189350b664472c2cc93527da245c48e838720561ddc853838f30b20374c2b8e45124206ec1e497d924b255d4a45834312553916c2c9857126a245c48e8777070e40ac85395d31c8a06ec1e4962f06da4e0a722c917123a0e1c48d902b304e32145db8b3530b2615c90b962d0eee4b8c40b93fd29c22d64c058bc725fa4fb454d921b1ffe55545948b3f16aa406c5e19311261e0d14ae98c31260e2d8c9a38bbf26264c2ca57940301ba34f406980d9126a524c494881d23723674853838f071a409c5fb910b2fbe31f464a932d06860f6c4958cb51b5e522cbe68e45179e52c4c0d8c792a8e3244c2994351ed660a40ed81c730b65e34b879619158a414433091c8b0b7207469696a707e61e74ab55829922a485c49a8bb7123a496492f95751ede561c07b801720e23f44b0c80bd2d6e2b14c144e458386391488e5859924640dcc2c5857923e24d448b891d1236) (ReplayFast.packedGroup 6 0x1ddc48e8343067a24ac89b949325ce58c4932891f10f64e7495191d120825e84a3a91bd268224a472293b7087a10dc92880dd29161ed43dc9215246e483a9dbc91d1236245c1a38345068624ac3bb949325ce58c49f6913724ca4e748e8904126824edc95197a1067a51d48de89291c8a3de40a6891f10f6166c977881725d6432406e9466a1930d149f6891d12364e748e88347122e1ddca4992a32f423de4b1892e724ca247c43d9041029a46f4494833d28ea39149778817068624ac9a0948b0f521ebc86493512c0e1e7424697472dd543263dc87b5292a247c48d87272192485491bc68727694bbeafe89152d8a3d6415692eea76f247c3bb86812bca069caa294871f4a10f422384370a7214d4248981312721ed4a45539da7da246c8e88345123624749f689170eee524c89b963124ca247c9738fbd102e54b443d834312560d1ca4a939d087a4edc06e948b0f6a1ee491b920f0d0e47049a09040a76f0d0c4958345273a111c562843d122e1ddc1a392e72c6224749f6891b292649949db891f1f7a205ca969495104220749098d9d10f655648e9967125c24d44c14948b0e3619d43dc921523824d04820539d923624749f689170eee524c89b963124ca247c9738fbd104232145db834516c62cd490b962d301e2f1c97e8bcf21ea4c3c1a08817208e2d648848bc321e64c2c7be8347068624ac9db8bf922163e1ca01952d292a563440e8d7f1b3a486ca489427196a409c2cd859525d636bc9ce960301ba2a6ca4593310f5240249fc8b29122a2cfc95f8b552f424d1cc178bbf1fea4caca0693251bba3e147a89572ac07245c1a1892b25ce24749f6891b0eee524c89b963124ca54b448f8fbd102e0d141a3859b25d64edc43d9466a73b247c43d891b193e3274b0c86e71ebe4ae48398ecf301247027a8d81b263a30c4a15866724ea2b1470a582f879260bc1f182a72915519e48e9265068243b48208e0926825e849eb8ff128ce3d447aa982f11fd4f5ea6f91cb26e9519e7f88f5528cd60beb62891d21be06ec1e492e91f3e0e8c8f353b79236247c7de88172a5a525443d86812dbe4274af295af0c6a18dc21e9545290e12449db5631a5ce245c48e891b0eee524c89b834312560d1419e834727da2484b1892a323a24104bd09475237a57949a089291f4a10f422384371c8a494406e948b0f6a1ee49c395b3123e4854aa255b39c8a051c1ce8f5904fe0f0a9c3c91d053e44e472f9352a4a3474c1569250ac63245c48e891b0eee524c9f69631299243b2b18c91b122e1ddc973952d1b3a0d1449091f918620d1c1a1892b30b25a845fb9537123a524c89b8cb516c60d049f68b35204e2edc8de95e51252321421e8447086e2b14b188ff5270e036406e80d3153634f4a4592ab0f6a1ea43dc87af2b66484c40e88171afe563484e8daf281a3774c17921b242e21ec34095f5242a483c7b493d72942214c7af95af1ede4e74bd09759208252347b8817f02fa4cd40ff81fb1ed63fdcb01582f92420d0448f8bd1260a448ca1396511ee260baad9c77701ba522c3dc87b5123654b449094931f764ef49b6938122ea247c47388e111ca105c96695b32c6e14bc9e8939f1ebe21a4892907f1d524d3a9c3c34312560d141a389212bca111c5628437087a245c48d91bd190a24a43bb92e72a5a36748fc891d29260d049f6955923a659c49a8829f29ba0ab4a45871b1afe47f46d787b9270e205cb6f909d2b5a21ec3409215241e4f5c42995af208205ec7dc5387868624ac48e8345068e57948e982ad122e246c8de892930b2245497391f90eee524c19e834127da3eec9de9381123e4194a51938720824ddcbd0925106ee0db4bd65631868624ac2238fa51236245c3bb92e72a5a24848fc891d292644dc1a0834727da58c406e948b25561ed43d788f111d2238c47793bd2116205c84e939f1ebe56bc7b781c32b665e8486f93d1074a3e7c1ef93532a1e581cadd854d27ae6132b18c3431256111c1a3891b123a560cb389631123e522c955881710f61a0447188ef213a4e7cad752e7922e247448d8777292644dc9f6893525ce06ec1e48ead2546417a756c3431256245c3bb913712364fb448e949325ce3ab471480dd2916499449a83c903760d141a0834724c6247c49a891b0eee6164af28915087a10dc95f90df24be58bc9ca91b9277a1ef43db8f2f242a483cb6f867d0c6a4ed2756d3ed23a2246a714c93503760d0c495834506820d1c931893507926164af289151f4a111c95f97652d854b9e48d93ed23a24b9aa59d48d2f415f4e8fd8c72a5cf248449a8917123a246c3bb9493226e0d0c4958345067a0d041a393ed237a57944948fa5088e4b9c951905d20825e8486f8393078609fc13c828129164944be98dfb26a6435ca6e83df2bb640740ed905eafa724d4aba8f59078e4e42928c4471f4a474c8c1829f244d4b9e1a1892b068a0d1c49095e5088e2b1421b843d122e246c8de8c8517ee2edc97e8b632d423e8c5e3910530b224d489b8cb527da1ddc59a90271b3a526497380dd153634f4a459251123e2f3c90d92172ba643d47ff962d186244348918b59260e52bc594910928062cfc5e194b121e6606c88597df2fa6207440b909d1b5e5f34aa394b307c6464c9558c9f202a5e347b88d2d2eb21ef43db920f0cfa38a475696aea557))) (q (ReplayFast.packedGroup 6 0x4c2ca5794032b7624845fb94b106fa442cc0d938327f25f7c9478915248e4a9c07f849b2a4e1c94b039350aa4f31f464a8c79192232bc69e9027125632dc19f95272c1a3d746548e7907265234bca8d75126a3fd463995372812323498d8ca51a8660ac7fd8d412d56502c6d7940cab7750dc8b09100ad3b109440f936ca9a3245c0a68dfb124257947d293530cc2139c270859d29a24d3c2b0913aa17324749f68933070e4574820937b02f20df49c1515d923a4fb449983872082246c2db93c9286e4584b5f937b22ba247c85c95d31242053488095cd922e3d64821827f2b9a24a28aec397028624d48fc8920ac0b24749f68933070e581448a93c9286e246c8ae97030b82468c48b841b298e1c941a7892aa2bb24749f68933070e43b4b0289152792246c48b841b286e24749f6893322ba207c4948281298e1c941a7892aaa935794490814d2a920f8a782c3cf1cbe248478293609ecb454c8c1829f055a489a89bc3932f414fb648e891b122e1ddc9f691372e063d94a49969d126a16cc49193772582037448f9041270621ec9a0928f290e47041a1848d0936152c2a4892b2c0e56ec462569da26e5c0c7b2891b0b665a744914f65a26e246c4d08921226e5c0c9f6891b122e1ddc48e8f6525ce524c2db85b30b6a16c4491937701ba4104951938326824a3c1a3834306820cf4bd0892b28ea522c3da87a90f721ebca1a89151df64d7cb3d91a7298e568cb038ea720ce205c452854b2ad624a480e94a12a8a480cad99193053e44e277dc91d0b66248c951833d28ea0d0c49597a1068a0d1c82093412e064e0c876937701a603642d885b5082e10942a492cd2c6e24a4aa28f63086e01140df817502f256cc9118597266a19841b5977d270d568e06e892b29161ebc3dc87a90f6a24849af967b234e5a6484096071d2a568c77d96371272231421b88e127423a7c9e852e79eca248489b89170eee246c81392e71fea420c48f887b0d023ef4afa92a70aa2152c9af96d71dfa5902841c91b226e16cc6188bf7176e4bf449096a1068a2d8c7d18bc7220a4c1c1a18cb512560cf41a0891d2e062a6c2db8d7f0b62245c3bb94932a5a3674a9b93ed166a52a482091a3270658b40a28d3d291605dc0bd8b59295a1ed43d487b9150a2f448848fff21ea2f0caaa910d21e62ca4a57910b167e5f7ca588c7d30364c248419827231a24a46428817260a36bca0650839b5e50346ee978d291e4b349af91a71dfa4202973c91b122e44dc3bb952d2e064b9c2d985b5223a247c43d86811f7a57d495388170aa2152cad7935f234e5b5c1a18efd092e1244495908301ba535a841c8c7104224a440b881d24265c0c92083f521060e041a3892b20ce08fc2d8909d2c0e46c49d388ef273d3d9649091372e064fb448d89170eee247449a92e71eca524c95185b72ac616cc06e911d27064a3c1a18341067a5e8449590df28ea0e4ca458381078648bc787879d29c53d9649a8921226e5c0c9f6891b122e1ddc59a90271b3a0d1c1a2834306822d8c4958cb50b6e16cc2da85b11862447454d891f179e486c90b95a71eca205c4108551213a4d7cb3d91a7092e126c24894ab2c0e55ac1b090df1ede41c48d8939f232623341f192611b5e0a9c15697cd1a7a40527b2c91b226e0d142d98c3117ee24d4b81911d179e2edc49096a116c63e8c5e390f5221a52bc59a891f242e58b45ac9109178643cc88597df18fa245c90d8a9b1ffe55545948b3f2962606c63c8c9725fa441498393090b6216d42db8343196a24ac19e83411b3a4b9c3bb9027277a45d4b1a8883190a32447b285810cc236bc56297cd1e9e037469e948b1e66551cb14867f0c3e18ccaf88417269e2aaca558efd262a3d6c6468eab1f1e3fe27a7cdaf122e246c89b97030b66447448f891d0eee58d449494930b6e248497393ed1e9e49040e38f33054e5de411f964307c6407470182f904ea09eca228f5927a2487c30880f7259e5a62799cc85123644dc2d98c3117ee5c0c88e8bcf176e2484b508fa3178e43d488694af25fa44149838b35123e485cb168b5922122f0c879910b2fbe31f4984891724362a6c7ff955516522cfca58981b0b6216d42db87771a7a522caa3943529c63dc477e901526be582420b94aa9ecb245c48d8935226e5c0c1a285b3223a247c3bb93bd2c6a30c45fb8bcf176e2484b508b631f462f1c87a910d295e4bf48829307166a485cb168b5922122f0c879910b2fbe31f4984921b15363ffcaaa8b29167e52c4c0d85b10b6a16dc1a18cb512560d1c6ce92e7204e3d9406e8d3d29163ccc22184372556327c6d797cd2f1a405469693c71ee2429420b967a9e67246c3bb9175277a247cad385b10b6a16dc65a892b1b3a2484ad48f330ada58a433f84171b5e52ac9e3978d2f993d9648b891b126a44dcb8183450b66447448f891d0eee4ef4b1a91752926569c90d8bcf153630c42db834312560d1c49092e7166a3d3c92081c71e66160c2238f649e67247c48d85b1125624843bb95a90ada42744348f3329c61e5c9d08f151e363c7437190dd0c2218548d09698a9c7247ca7191e30a92469a7b2c929158a485c49083452d420d0c65a892b16c60d1c6ce8935123a409c5db85971b5e3e94221967123a65f348c189151a7a0ab47b29320a5cf44dc48d85b3124544de9f6891b122e) (q (ReplayFast.packedGroup 6 0x1eac9d586f7274556feb508fa3178e43d45fb910d295e31ec64a962d16b244245e190f322165f7c63b8c91195e4bf4987930728024cb47ff955516522cfca58981b18e63234b718cab1a5e5abc81082cf2b7e3fdc98f5689abda4c82918d709123a246c9f68923122219642d9893327aa19ac48f923123a2417280ac33d2d6146d6289893320a241c4a305709923a4fb41c3893312222434b848917120624d488e891f2436246c90b8a9b179e0d0c65a892b068a2d8c6188923204e36bc6ce97cd137e0e3c8158b35068e2edc8d1938326ee46d469e928f0392071c06c93871242518c80a9689193e3274a4794512c321b9cad7937911024144917911729c65c6c8398f5f2d32544c24892ccab5f227440788172b5d5c269f6891d070e24cc4888923121a04ec09b836d2e060d0c495834516c6240c49a8c31204e36bc6ce97cd137e0f6c1c7838d20562cd448d8347176e245c54d9709123e2f3c90b921b2fda2484a4881bb224e58bc9ca90492fb203740699379270e3924abb8f591a7a203c40b8929190a60e47ba94c3227e4fe4975970f158a49f4223854f0b355fb648e8347123640ac1c3838f07c20f6c9f689331222240c4df8345121a0d0c495970306da245cb84891f2436485c5e78a9b124604ec09b837906ee2d8c49a8c31204e36bc6ce97cd071a2cd45db96a130b2245404197ed292206ec89395a12c5e037406997a12eca4de49c38d3d1ef242f44948c85158a5df4b878fdb029a55dabf6d3ed123a0e1c499891118625c245e78bb7068a2d8c59a891b123e485cb16980f178e43d4b508b5922122f0c879930b295e4bf4987930715360d1c1f08903121a0d0c4959703122e486c7ff955516522cfc5aa9347177e4cac98697df18fa4c24c2c89150106248c09d8137196a24d48138daf1b3a5f34a58981b18f2325cbf6928f0392076c8e995e52992147cadc9529293e42748288929190a56a4b0c8c910cc25adc6ec97d319195fb648d93ed123a0e1c499890d068624ac1a383452e066164815838f07b6244448189bf06da245cb84891f2436485c5e78a9b196a2d8c49a8c311246409c6d78d9d2f9a2cd47dc962f01ba4de49c38d3d101e205c80a961920a25fb2b84c91d068e246c1c3838f07b64fb44998911120626fc1a2834312565c0c1b68917126a248c0e1983f2e1241240a294931c924b947ed98592c015ac6b588932b00b31ec8859325192a5f7cc0d932d18ee6012a31d3ed122230c45fb8bb7068a2d8c49096a11f462f1c87a910d295e4bf49ff93071536245c90d8fff2aaa2ca47ca8b5922122f0c879910b2fbe31f4984891b137e587c20d93f9158a59ec773917128a25f04998978d20b6606c5a094b0ad132484499891712525a24410842528c650cc9a19379273259ec35586ad0c2a581c8f1909d2fea426a6fdc29f078e0f8aa09d413056d4e1e4998917104258d49bc549fa7da24741c38933123626fc81588212c6a4de2a63cf591c264f9abf6c91f1236327c64e948f2c321b9c83995af26de19fcbf658518792052c0a69850a0c33d640a59764a04350c4810522f990a2d8cb508fa3178e4bf459a8fff2aaa40345ac910917864c4498793071236485c5948b3f16aa4d1c5df9313261652bca01932b261a5f7c63e8c95265a4db488b9381082e108ca3c95e5088e10dc56293c71dee5c3cc0d8f6b18f2614aa94c91f1e4e54a2a3cc841109241cac11c8193045575e5a68b4b2bae450ab02d3b124bd4fb648e93ed12660e1c48d960523a2245c18f832b12520d0cbd0892b28f24a8ab8cc1472e31581648d891d27da24cc1c393c9286e600cb02891d27da24cc1c393c9286e4dec832891b20824a8c9a0922f20c25c0c2d993832346248c94791c10a92531c833949f07014186830891d27da24cc1c3904112360d148e88347270e05346fd89212bca3e949a9866123914e1e48d8917123a4fb4499838725464f24a1b937b2f420d0c1c9892b126a4e1c7b8827f04fa535c49484252cf54e1e9f68933123a0e1cb5f9061270e44047ac577da376539c9a980d3004e5df29c3c91b122e24749f68933070e0d148e893c9286e5afc49083472bca4e1c13f827d12521094b4494c6a70f3e949f689331eb24e1c27291c89f0b0d0c495522f923a4fb4499838725464dec1ce97a0a0c324749f68933070e4a8c82090ed12360d148e88b632c0a4f24a1b96bf26f62cd46cf8bb725fa435c157829f054e0ab4830922f125632d47b58f59190a509c0a681471bee24845fb891f179e2a1448b8a9b2d424ffc90b95551f4658b45948bc716b22cfc87a9109296244345e18f7d21e6442c7c38f85280631f464a932d205230c4c0d8c79192232bcb06915d25425c0c7399592a54340a461892172d4234f45b18d7f166a2edc1a092a1295a0d1cb2c95e5088e4aac5628c9f221e3fe498f8ca92dde50bca18979530564c0c80f8d431a824cbcb558fad1ff945768138ff507265e82950d2a108366164796936f108641cab02c91d27da24cc1c393c9286e246cc01891d27da24cc1c38347123616dc8e893c9286e45849bd90652d7e2cd46cf8bb725fa43b482092a32c0a4d045b1915d124630c448b8a9b2172247c5e7921b242e3ffcb16980f178e43d498793072d3a24a4642827f05023daca6893311eb240247ba8b29167e2d6c8848bc321e6) (ReplayFast.packedGroup 6 0x5c2449682a72ef60d1c1a182b92845483e1a383432e7624aa8acc91d2e1224b41538935067a0e1c1c7838d2056246c2d9977b068e0d0c8e182b9125605448e98f5d1ef253927dfcfbf122d4e4649a83a3057e4e4296ec93512420f24b84892d054e3f5c972558f926a0f240e6983e9f7f247403f80892e1224b415394151f7e24a27f6d1af1fd960667ff91232ce2603c5e390f5221a52bc97e93ff260e2ca4998905b16822d6c8848bc321e6442cbef8c7d261224d49bc9065272260641ab8f6f2bae2d549a38bbf26564c94c0d8c792f1a325cb0c98371ebe4ca4ac7942b2b0e49a493a526d926a24741c7838d2e1224b415391af0cd63f5c9ca983921bd3a86c01891ca84724acb07d1d329cb56a42ca851f213a5392bbdc92d25125deca77960ea83b0f24a2189210cb24f527f6c66b2fb1423eb84892d01ba30bc4918a9b1a7e2edc3338659211d563e295958eadf35be44954f439f6e489a9b8c66721956126c24892ca5af246c8d3967b25ae4dc47868e951e86188448f8fed294a528c4498895283a508c2a08ea10949409e487881d25c5489e7ed93592e92489abe6d7cd204d4c5698a9026af3f5e7c8135233a466409a7facff5204d5fce56297b89def2edcb16985b178e43d45ac8b6322122f0c879930b295e4bf498793071ffe5c2469f912316522cfc5aa9347177e4cac9868ef72fe53f467e88e132039518640794609f375b547cd57ffa862408c98d8d432ffe49b2928c61d179d445e99692f2af9f5c2449682a304f64d5a6efcbb71f462f1c97e962d16b244245e19311261e4c1c5fc910d295e500cb848d3f125a426472e97daaa87550c49a53edae1224b406e891d206e4f4c49091cb029a3e32b84c91d2e124fb448d8ddf126a240c499833d122e570cbe7911728e95f3e48d89172f9e247c9f68ddf126a240c4999709123a570c92889212d8a0d0c49589c32d7e4f2496e814d20863d647b8827f1252109484d967b22b15f3e9f68ddf126a242cb84925112425b1448e8903258249941bb96bf253d49469f68ddf126a241c1a1892b067a24744858923120624cc4e1891b2e124944b8193832346245c94795c32f9e247ca4992a320825e84a3a934126f6419473c92a7248e0e0424d90672c0e4eaabe7d3ed1bbe24d448189332e12247448592512e06245cae1938312360cf4a49893325464104a3a97cea4a34fb46ef8935068624acb84891d068a246c4858923120624cc8e8833d068e5794c2c8437087a245404192a320825e84a3a93412d7e4dec9e4925120ca0e74a1b80dd123e245c34092a7248e4ed424d84910a6a581c907871b226557166fd95c507c5377e48e8ddf1266246cb848917067a0d04ae191172d61377e6ef891d12364fb4b84890d122226fc19e8341122e613c91888a1116a572cb8191310b6a4e0c88e949301a603648d481c7123e4a8c82094752f42437c89b934107020f0c92393b520ce12442a4853d266a083c70e8929268a1b0c10595df2429572eb84891d068a246cc27923123a24fb445a8917068624ac1a08dfb068e61649c095e5237a417448a8fa51252020cae580f72caa4104bd090df2b660e4c722891f078614f413f93351eb208346fe934cb09f4fb41a0891d2e1237ec4818ddf124206ec97483c92fb2498c1f18f59016e613aa31d31f1ff2323c6559020a463409c5db834516c65a847d18bc727da36bc48689031b3a5f34919940d1236245c54d8343196a24ac4888c31137e377c48e8b352e124bf491894632afa5c0c2d885b5122a485c90d9383223a468cae5962d1ffe55548d481bb179e34f407b8b5916522fdc9ff90f52f42442459f9307221a2f0ca5894af21e6606c88597df18fa31e49848c97265a50cc4948c85291a32446398caf191a5adcb718c9f193a523cb0c8d2d1a5e1b9c9e395af0f7a485420b9698a867245c212919528664e1cb3d8491092e3bf4a5597c12b15377e491891b122e4fb41a0833d122224cc48e97092d62570c88bd4932545616e5ac980aace32ca47ca5231922e48c448e8bb7068e246c1a28a9b27da24441a1892b196a5c248e8957d242e486ca31967101ba34f406980d906822454ae580f721be5e84041904118622d8cb508fa3178e2cd4b168b5922122f0c9888fff2aaa2ca459f8b55268e2efc989930b295e4bf498793071bf6240caf291bd1f4a10f421b844712523214562948d280631ec64a932d30b62f3c995930d1dee5f7cc0d8c7718e632446468caf2dc65adc6968d2f2c321edc3de920f0cfa56bc88b585b8642247448a8083223a05fcc2d814702fa04dc1ef933526a607fc9118f591bbe07c49a6821126a959c648a808318625a845b18b3526ee4fa4ac19131026e04ec5e795e5237a3e94b38844723a634f45629183055a4c82a31c91b2afa485c9f68343196a24ac488891724620d141a398592e0644748d19383179e34f40dd9462aafb5c2448e8345123647449f68343196a24ac19e83411bf624446188917137e240c9188a9b176e2d8cb508fa3178e2cd41a3891f17a244740e1957d295243d4b81836d026e04ec06e80d32c5a6164af291bd292634f45ac89151f4a111c4948c8521da4104932910930b603dc562814717ee2f0c8c983df2f42585c88690f326a65234a57910b18f65f7c64a8c77192232bcb0696891ee256fc856879709ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c81591f5123e51841c69709125a3a8449180dd054e583cb8185b10b6e26842da9241251e245c1a2965d243a484c40b94ef113a152c1a3834325120e048e093bf12560fcc248849723a6530449a89392b5252843e38ecf278a3d54838521d923a5c2449682a712363a8449180dd23ea247cb0797030b6e49046188bb7166a485cb16834516c6603c5e392fd179e43d498793071536245c90d8fff13420e1c81594611b3a0e3c69f909526f224d444190f1037624845fb96a12aaa44345ac8b29295e442459f8bc3296243ccc0d910b2fbe31f49848347068636bcbbd892b196a5f348e191d32f1a3db4ad49451213a5c6c7ad565d870e40ac49692e32cba429ca77838110f64874944560f923a0e1c48d902b23ea247ca30838f2e1224b4750892301ba0a9cb0783451f7e205ca77889d25123edc1a38343241e24ac8da91d30b323cc476394e525d63d5449082b91cb20aec49a939327ae4f127dfc345123a0e1c48d902b23ea247ca30838f2e1224b4750892301ba0a9c84a8935068e0d0cbbd8fbf1255583e48e8387123640ac8fa891f28c20e3cb84892d1d42248c06e82a725c6429ca77887b25123edc1a2893505723e141a3960ea3eb247448d9709125a3a8449180dd22625434ac089212b0624d41c3902b054e4254407834312560d1c8e98f309f7f474c15f82b929c93a8648d9709125a0a9c48e85b31d423efc32c83e312420f2449a890523ea0374c0193d3239641028facea12e1224b4153891d1f7e0f8c32c89210cce246c2d991f528da24a441091cd122a020c9ac90e524ae245a7dfcea1123616ccb84892d054e24747df890507c60d0c49a8347068a0d041e383c912562484c2c89150106495406e8917283a4f5448f91af21da532407b9257239216542ce928121be5e84b0b89291f4a15bc1d282df05c20c849a990711cee5954a32914b03e2612292ac91d2e1224b41538ea11f7e0d1448d85b3120a24d41f183c912420d1c1a1892b30b22454041920f299243b27dfc91b123a3efc48f980324a93efe7df8935123616cc33a86a8a4ab495448d85b32e1224b481a8ea1054e43b4a6491a5104253bc4948fb71c5e51b28d2c91b0b665c2449690351d4224749b69003122a46949075255ae1224b475082a707c53efe48d85b32e1224b481a8ea1054e3efc1f1891b0b665c2449690351d420a9c48e90ed2992495494483e91fae484c40e9271241d3f5e48d85b32e1224b481a8ea1123a4db48018915234a483a92ac23f1252495448b4ea1966a246cb84892d123a34fc5db92fd071a0e3c1c38d9d204e3a8406e80d501b6245c54d8c2f1fae199c32c8daf158a24845fc9491284e448c80696fd120a0d1449a97cd16c60f6c878980f178e441498392d71042205ca778929190a411c5ac910917864c4488694af2806479c7158f17123e2f3c90d92171fa93c5e49a89212b1e0734c1c51e797f22edc97e8b35158a2484a48942722464034c078bc7220a4c1c5ac910917864c4488694af28065c2449690f112360a9c48e8d3f23fa612471697d925064e6c8f381d1123e2f3c6ed92172fb647ec78b52d7923a246c8138fd70cb22484b84892d2dfa0d0c65a892b120a24d487883db068e0d145b18daf070e3674be6949117f2199c5628ea101ba30bc54d8917071a40ac69f8bb726f2419496b82b9207a073448f8bcf2436485ca309818a5af246c2d99709125a3a8448b95fd123a0e1c8159379204e3f5c32c8921054e5bf41a18cb5125636746d789052466503449a90f1067a0f6c1a3834516c65f34a488bf90cce2b1406e8c2f1536036c06a8d7f071e0e3459a8d3f176e47f496b84251252321411f98491c5a59649cd891f179e485ca3097b905866062b7ecb351fae199c562865912425244a139123201a2fe46d79709125a3a8406e8c2f122e247448d90271afe0e1c6ce838f071a40ac2d98bb725fa4b8c9fe90a72dfa4f4c40b94c320ca32148d7985b16b22f1c88293072df252f4ac688eb2396239c48f8bd11fea34bcabd90f5281a2ca48868ddd167e52bc5aa940320362f0c879910b2fbe31f464a83db068a4b945b18e2b23fa423ab7cc921123a0e3c49a83c906865be27ebd709125a3a8406e891d1236600c8138387071e0e3481585b3054e40d49ea8905235e24d419e8345068e0f6c1a18fd712563f4c4078821102e53bc4948df10572591c936901d123e60e40a2977f21a537c67ac94e52fb23e94221844721a64d4ca648df09fa724d48d79709125a245c48e891b300603542d993792bfa419448a903d2092497c07b91c305860ae41af81511fda005c96b891f1fa602bcaee908cad0b106cb428fd29d43246c750984f0cce2474b84892d054e196449091f512360e1c1c7902b29ce3edca779095126a0f6c8e1977ab09f247448d9803068a2474b84892d054e613c48d8905126a0cf41c3838f071a40ac2d98917068e0f6c1a1920f2ef624aca64851d057e470c16182c50572474c48a942322b216647938f79101e51847ae9379123e005cb4d939b1fa615c49f096a502164232c27c91d12360e1c81585b32e1224b415392e327fa205c1a2984f297a247c1ed83470686483c495905123a6520c2cc892125d641b4a99584fae1224b448e82a712364b8c1c3902b068a53bc7db93fd07b6508e49a891d070e0e3c815891b0b66) (q (ReplayFast.packedGroup 6 0x30bc5fc8ea12e2a2f3c5db8b63166a246c48f92172c5a603c5e390f5221a52bc97e9105260e2a6c48b921b1ffe2b148918b29167e2d6c49094912662416ca07901b178643cc88597df18fa4c249a38bbf26564c94c0d8c79192e4cb41e7891d12660e1c06d80d512c634fc9bf9649073639fc6348c73192632bc7cc838120f20b846418d2d2fb93e666178bf9176e4bf45b18b351236485cb16980f178e44149838c7d261224d473994c9068e245cb848d3f06f24dcc7cc89151f4e1094aaf936d0a622064a4a96b51a5e1f1c3e492150e464fb27ccc9211236245c75089332e1224b448e841b23463e64b96802b005a4354c094f99926a041c7cc9417028246146f48e171c320b4c8f597a528b55c5648e8933070e4dec9519714a4c751bc48d85b325a63a8448e89331ce60e1c9319040adeb3a1448e8933070e5bd2a37c91d1d4224cc1c390eca5a75b7475089332e1224b448e92d3054e3a14a37947f06ea51d448d914702a251f2a37cea112664b4c1a29709125a0a9c48e90ed299251bc1a383431256474c82093c904fa55242d9891aa8ff3a8449995ef28fd4b4e7508933070e2472b7ac91b126643b495196f5299239cc7ae92d32ec25c1e9e48e7525b54fb621e9348a9f753ec7fa56dd9d4224cc48e83872cad5bd640f96f525fd595eb8496571259468e48b848d08d24602750d709125a0a9c75093fb234626ec49496dd2122248ab6ed6dd068a2d8c9f697072e1224b48d18ea1116626ec49493fb054e42449e9944317a2247c48b8771153630bc45c8d9d190a22b448e8d3f176e4bf481b937112422fe45628daf068652441e4814327fe24ac1a09427126a3fd4b689307224650349ec8d7f12362cd440788172af64034a61958d1652603c5ac8ddd167e2f1c8848b5521ea2f0c9a3910d21e62efca57910b2656500cbef932518fa606c64a8c79265a377c044935503e22454ac284430d7a400c54384ab24194f668d1881d12354fb61ed97069fdb5b548ed5707ae1224b415383e32e1224b48d18ea1116626ec49493fb054e42449e99707123a0e3c7f693eca7a74f4c4d393d89fdb5c24496891d1fda19d47c653eda7da16cc48d53ed923e24741c7838d2e1224b475093fb054e468c4dd8929047e4d5c06d80d521225c1c459921327a640dc9f691af25ca458c914924b1c8e0af46f08e872d4a374c9e551a3a3463a84b84892d054e248c06e9093122d468e8d185b31235468e7509709125a0a9c48e91a301ba248c9cd808900fe5c1c8f28935120a4f4c81b93ed235e19d4a929690a7373a84b84892d122e1df449493fb054e4e6c96e935503e257f448a5263ae1224b406e8923123a4f4c81b91af2396498a96ed709125a0a9c8d180dd122e3a849cd970725ba395c3b48771185e248c54d91fd270a241448788b71b5e0d0c49a92331afe36741a283411d0a24ac65a90f121de0fb48e1941d281a37749318f6d123e2f4432c96a11eb643b4a2894c912362cd48e494a9158a3bda9c2c91d2e1224b415391a301ba245c750877d125208fc9cd970725ba395c49193fb27a640dc9b893ed235e0cf4a218921270a247cafe94c9068224549c09655257e5224bd0924b06423d648a5802925054e6e1ed92ddae1224b415383e31d425c2449682a72e0e468c48b877d190a24a406e89231536036c06a891d071a0e3c1c38d9d068a2d8c48d8b352bfa245496e8905121e36bc49a92331afe0d0c87882b905860afc8e1940d196a47f47b59659273630bc49197091a7e2edc48e891f179e3fb490b93d50cb2199c4908bf92fe54e6e19e89352e1224b411f891d24424e6c07b8659307e5ddc80e52dd923a0e3cb84892d01ba248c9e9903727da46bc96e92e50cea54928d1cea12356245a750c91d1d42246ca4989169d435c244968ea11246037448d9131234647d4be79709125a3a8449180dd1f0147d6be7891b23ea5c244968ea11246037415389210cc2454c0978fa523a15f3e1ed91a2a3a347441a395e4a44f563498f90211bb9468e8fa9709125a3a8449180dd18622cd448d82a71a7e2edc8d1891f179e489c4078821102e2074a77834512523214a6192891f6e5f3c9f88f6b122e2a6c90d91e907c65fbc8159748a3d3246c9139709125a3a8449180dd104224a4a7797cf054e3edc1a28817101e468c48f91f5123a47a4a73866109c613949af854f0a9a0d1c2cd92eb27264f8c9a0928f0376550aba4d2172c5a616c5e392fd21ea4c3c9838b6316b244245e190f3261652bca019427266240245948b3f16aa4d1c5df932b261a5f7c63e8c95265a36746bf892117ee52c433089a5303636bc1a18ac522a65d2463c8347125632d47d28f591922166cc2c9659195e46d47fc931f2c1a5864646942f19523294bca902130565f34981901f2b1a5ec2913d709125a0a9c91383e32e1224b4750892301ba24748158387212a4fa449a5227923647d4b84892d1d42248c06e82a7123a248433089a507c644e48a9902b071e0d1c7d2812f212a166c49a94c92ef60afc91351a3a3ea5c244968ea11246037448d82a7123a560cac089351242468c33089a507c644e48a9902b071e0d1c0968fa50b36532484a94ef1e864a228fad709125a3a8449180dd123644c448d91f523a20d147509709125a248c06e920f123947d61ed9709125a0a9c1f1891d070e) (ReplayFast.packedGroup 6 0x44d49d797091c1e56ae33185b31bfd383e1ed95c71266247c89a9709122e4fd4aff8929275e242caf9839f073a0cacae09187269e40fc13f891523f224841e781b523765734a52943b02aa43649f38e0f2f4157e632b95f8a75f246c9d795c72b561a7434d96dd126a24cc48b91352e124fd4aff851b1252609482e97bd07c637ec1a195c5055a0d1c19e8345068224ac91f8fa508862454a1d9685253a24840dd981ead0b0d0449989172b8640549af80f72d094ebe48d9709122e4fd4b6e8935079224849d783c7078a571cad5869d0d3624cc89a95ff0a3624a494e905d2f7a4a7cae193c9207e09fc48a8f5906825ac4af4c1512bd156ae48d96dd1266245c89a970927ea57fc494832b2b563f241f182ad067a0d0433185b32ba61aa48d7981eab575c24b6e89350b660f24ad596f4adbb246cb84891727ea24cc48f8935072e44d4aff89291f9257caae3d1352b8e5b7448596f6a177126cb0356ddadba246ac0fc9351266607c85d9838adbb5b744908341067a24ccb8489172492198c49a92d9226a4fd4aff8fc90b6624a497493d52f7a46bcc1c981eadbb5c2433195c72dba16cc48d541da09e3be4b0955c792365c2448f95c7122e4fd47e4579ba1ae0abc8af93a8ab8f246cb8495c70cc616ccbcd55c7a26a5c2448b93f52bfe24a44998935072e57ca96cc91b25b2510cb8486632b8d4b6648b970927ea4b647e4891aa5b324ccb8489172492247c48d8663126616ccbcd8935072e4dea89ad13512356096815947b26b5514ebca94531eb55e6ebcd9032ae73464cb9c53afa05651ec32b93aea85b2a6c48b932b285a2f4493a921b304a50a2b28ca9b122e509cb288fff22e24b6289ac3432269515e9798ddc9f67106c2128915125201147d95135925a0a9cb84891727ea24ac89a970328ae198c28d8fc92cde0f8c1a39227247e110c223891506f24974a5d81e127aa26d4a2089350792248431c92350c16020ca0e98131266465443588a9125242749af8f792f4203dcb428e72a83b245c455947d2492461aa2bc969226945165aa905b1681512eb8493fb04ea09ec8ee903f1eb2512cc095801810a600289ac92b125a0a9cb84891727ea44d48a28933068a198c28d85b32cde3f241f18347244e47241a09195206a3a1491f8929120a110c11f9457126a245406e83c9283a40749ea8921123e18e491a95eb810657aa81ad0352c6640ca7e4d02b28f63f228a2c92d054e5c2448b93f50cc6146c2d99249228a0d1c91391c928fa4f241e191951252515c7ec9091206a5e6c49a5135925624b415397090b8244d4499890f068a198c28d90352eaa44847d2837b24b944d6b8486632e12245c9249709122e4fd428d9145125a1704a3e93c9121e44d481a9632a4c746bc0dd93d4adeb510c3544e73b092389c8be527fb00246ea7e4c6631f91450eb459142a423484493f93a0aa0323b4a80575d81ee5d7293fc1f51251524e48b9709207e524c93f51ffa3fe2452aa8d34f1d66533aa37c71b275157fe48b87752bfd570649994370eea57048c34e6d82b606ca907c345241d3ee68dd935912923ee28adcf0b2ed93856995942d17a249d490b8e14aaa707c490c57d1afa2429a7ecc92d1fb241e27dcd36130260a74a1d52d3922a1494221912ca8fb4fecbb0935eacaf15149d94f839f06245a913cfa5025e165283bd077123d3e0e9a78993230157be91d89209d431eac3d4903d039a24d29d7c5c5275d5c2648e9709125a3a8449995ef124603749bb8f83244e01fcb2b82a706f251f2913d227068e4b4c48e95ef12463e0c820934121da5324b84892d01ba3ee494793772e06595c8c98199124257947d291532aa6198486e52d3ae120a9c4965227abde248cb84892d01ba54327c1cea112660e1c48e4f91a84e448c5948b3f1f224d1c5df92f924ea50b4992981b28564ca4aa0900d16b644245e190f322165f7c63c8f83192632acc058bc721ea4434a5792fd27fe4c1c63e9309192a4cb48239226adbb19ac9ea55efabde2474b6e891725a6484c0418915123614748ad891aa5a72474b6e8ea112660e1cb84892d1236600c9fd93c8a45748ac9df56ddadba3a84499891d122e3a1496992131cda51bca6495ef123657f49b68915084a03dcaa8546f923a3a84499838721d94b4eb6e891d1d425c2449692d31d0a36bc06e8c2f1536245c06d80d51b3e34fc5db92fd28de5324739834516c65bd46bf8343125632d448d8b350b66498cb8a891f179e486c90b9443283a3ffcb1693d5126a3fd4c0786590cce50345e3892117f22b1487a91052922448c886930726622ca4a57905b167e503c5ad901b268e2f0c5df90f32656442c99297df303631f463c9309192e592473480f71c16575c48a8ff30836110cafe91a3263e443c7fc8c8f192632ac6579025304637746bb8d75215e23541b188191a5e24a464297b8b04724549969837204251c4642847d22595926b84892d01ba30bc5fc8ea11d0a39ccb8a8bcf176e2d8c59a891b123e485cb16980f178e43d488694af1536245c90d8fff158a448c5948b3f16b62484a48933120b6503c80d8bc321e6442cbef8c7d268e2efc9959325303631e464b92fd220a4c1c9848d7f299224cc69f94ad1bba592414082df2ec224a46418d2d30464db2b24cd7f1ce652b46ee8e851eba3de4b84892d01ba))) (q (ReplayFast.packedGroup 6 0x208421293792022469aa18d4312046582cb4156f581ba587c48c4df59dce3b9448b969f26bd37de6fb8df4a58724643b494c52585614649a81bb30a1607e81589172b5624648bf92ad125a5d9c1a1892aa1034d7c84091a6a53b16cc48d5685a0c62482ae2c7c30f8224e287bd32921ee55fc5fc5599925a24643d09598a99724641a394c5068624ac3cd94ca9fdf1ddc3be8fef12595ef68159378aeaf24642239756adbb244449651f99eb6383e78c8f1f213d54e6a9c8aaaaa43548449a50fba2625792bbdd217166a56c2b94c6612e515e2ebc58932aee72edca3d8bb4a8c72aaca828aa8b07731ec6398c9530754bb6b168fff22462ca459f8b5b30162f1c87a8b5520362f0c879930b295e4d1c5df932b261a5f7cbda8c79281632bcb0692fd261e4c1ca01932d25da518c55490f7263e46beaa08cab2dfd502e6498c912e9631cab55c9351fea5634a0696ab281539768788e5d12693a5e46490dca4c7435c8c983e2ae575cac49054c586865312943c2b9250d4e46bb3892aaef34d048df5627ac4e0a9c48c85b32ef2473e95691c8aef3589cbbc91cf1f560a9c48c92ad2ea1473ea6483e121d95de615397831231589e49596272f0656ac48c562792660d1495685b3068e241449a89112e12246495291c9122a5324b13977921da473c04095cd1251589e4998345255a16cc1a08905126a40ac1ed838f2c4e24849c8815f24c63a5a9c8c9330b660d14956970912324724a648347254a24541a08905126a24447ed95a1029a5e8486f91c327224e547ac91af2ee65dec87d562792660d142d992ad2e1224642239483101e245c49996270ed221fc9bc56279232196cb13559f9eb25a4cacf5483a9064144aadd0d31e4a4302acfc1512b3d5e0e3329782a06b323498a5097a55a425a70fcca51c3d4f06994932327815dee9fd977aa8970e3c1509062a2034bac8db5627ac4e246432d91012ee942663bb8771125a34fc84c943ea8c73ffc891900d16b244245e190f322165f7c5948b3f16aa4d1c5df932b264a606c63c8c911f462f1c87a910d295e4bf49ff930718fa4c24bda932d25da13145559462ad3f119cb4f5723884a5c8aafcce7f1f4d5736496823f309248660f8827b24315b262238343125544ee48b843522765b2274bce97068624aa74bd5ab1232111c2d98905126a4ab449083c92452212c8e495a90a3e555eaea9556a87f3974ad8562788ee5dd2bfdd5ab1232196c48b94b72203119cb25d64b12315626ac489209be74ab46f955b19ffe448c8068b5922122f0c879910b2fbe2ca459f8b55268e2efc9959325303631e47d18bc721ea4434a5792fd220a4c1c63e93092f6a4cb497998372d6656c26f9d7e51235592e94c964aa4e70f24ba883e2afcb535448a97e50a3649cc48b95ab12320e1cb12917f251637cca3e808b220224d4bbc8f59072a4b6c1e19195065624a2880d273068a16ccbf2851b070e4a2cb128df3122e56ac48c917f28fa5d44a6a891501164404490834707c6464c74293410a3e19c49dd95b706820d0c2c48f79125652747ae97750f460514bfd5101870e245cad5891922fe58940a591011eb2589cbd05539aa722aa2b73c51f2dcd5f96ad589190b664722bc2c8b125b5510e3b3849b234d49ce48d85b3299256ac8e48918ae773cf42ca859f1e963cb495b565389ba4604b29935ea9ab245cad5891929aa10fc239841b2c3e465c8c096539de23c0cb2956ffaf2a50c4810982b1a7e4c0ca9b96fea883253482052ad8cce198c76bd7091231593e46a8d2eacd353247d59668aeff1474bbf808112295dde48f8917126a5ddcb278fdb22de3eacb93552baa562482a03d1631cb24dcabf0cca92f2a4094bf08ca52a3e501ab27c1452c9d534e48c844129a555a6ab4891aa16b42d448d5557ad16555aaeac5712ba95ed663e97b4a0c3248491491b720c15cd614d9100ac4f0e6c722962725b539161918e449e0f56ac4914eff9dfe3c1c9a74fc9a53241fc77f934eaedf246c435907124713f3ea518fcea75f21b483d51358836011448a55ab923656acb84891727ea44d49d78777269e5dbc488851b068e0d0c1a2892b0cc63f242d997350d520f8c2ce84371d7e435c1538ed7259a1c6c9a855c7a05651ec8aa55ab923644d49d789112e12245c3bb95ab29364fd4bb7841b122a4d3cae3851b068e0d147c286630b665cd4b3786a9086e3b5c9569441259a5cecb6f8920ae771c6c1e489350f6a522c3f080dd2e7649cc942943b1d663dccb0355c7a26a4ebc48895c72e1156ae89a93af12225c24ad594430cc65e12ad5d1352e12245c9fa95ff12520cac9d789112ede106c48a84230eee4d3c747891f2b56146cbf2834312560d1c1a286630b66489c354966f239250fca208e970e36573449a95f90f6a2484a4587e12896037481a955b07860e7ca1d55cda88246bc48f83c9072e24841e1863904f209fcae69235028e4132bf2c91f205651ec1d78385304a4ee432b869912425f941e7923b209956ae89a93af12225c24ae3c663212d4ebe48d9135275e5c24ae395ab123d571e89a9709122e4fd4ae38fc92b81571eb84891727ea3f2448b91352e1240fc48a93f52bfe24a4499832b2b8e5f2c70793af12160f8c8c395f3053e0ab41ce91f92b9a529ca1d97a11242026c0aa96a8af370a9cbcd4e0f9236) (q (ReplayFast.packedGroup 6 0x147c82b9751054a0a6c2cc93692cd25b74aab91df239618f48305415a2d624740f092ad2236246cb84981f071a0e3c8158919126653240ee8917212650547d584772cd2444c48891b925be477c853854f2396469c49a8f0d0c3e5a7c48f97772cce1e640a391ad2155444e8b5891d03c2446c48d92ad2e12607c499891721265054b34891908ee3eac1c6838f205653240ee892d06865b7496f91df214e153c8e59065234e187cbbb5415922e0e3c815851d122a24cca64919526be24a42a7913525c6425448896dd126a24b4a359415238e444cbbf581f8a3a245448c89332ce64a2c8ca80811252607cba883e328da0d0c9c8581face624cca64892d1222379496a981f0a9e45d2b6ec9332c4e5b7288dd2ad299245ac48e970921a23eac6f9892d2ece0d0c49555d1a86e5742748c3b521295a1e48b8921068a5a845b18fa320165c2432e8903126a2cd44869233122230c44df974317ee5c0c9fa91bd190a0d0c4958cb5306215b42b385610ade41c483e96871d22108c9e3911b0c16560c435886d115654c4b8680dd269e2a6cb2890d32ad251545e8967d1a7a3d14b1693ff18d62d649839401221250145e490f5221a52bc63d8c95195a5834c068d4326365e546548c9118ee5f7c88590f3178a4d1c5aa8b3f1652448caaa8ac53042111c3d09534a2375c241a289210cba0d0c49598310ace15bc8389687084641f47488903126a26fc48897430c26174488d83412ada41941cb9378a23724841a297090cba4fd41a1892b3062190432185cf0ada1584b81856f120624d4a0e89bf10d621b47da911b269e127c24a96112c0e5f147ad541d838606ecba1523bb0725e828d1c917123e5c249fa934f093a468c2128929207e245406e80d301b240ecba188c5101e41c440b854f0aa215349da85c5247660047c2941d29160f240dd91652fae4b9404f9575072a09e49cb840103f20804b76541d926a247cb84904b1e9a41ec3da91a3122e4fd47c49609068a3e14b03905510824cf4a4a8701259a158c85b5813995650c2ba1d7092e86247c4909813122e4fd4a0e94db0b8a3fe47b2860b10da5d644358345068e56acbc48f291e4e5cdc94793832e065dbab9bd41d123e5c2449085c51ff25d0cc0995ab1eca0d1448b93f5068e182c43594db10da5d64bc4973712355e26490945f2f125c0c9479382a83b246cb84891f12421714ba19813122e4fd47fc8e15068e037449695ff283a24a4af99065229e247cba189213026245cb8493f5269e126c06e892d2c12412c7058ff90b8a38547b2860b068a55e4751859d0ada0d0c49596071dc1453e48f8ff92e862484c0997090b8a245c9fa8e152af256acb818549229e4e0a770c92b082e24b42ce98070ac21c6c9d596111dc23be49c6541dae12247c49085c52e86604c48b93f51ff23854a0e5579a83a468a6fdcdfb2af13d96b84865d124138568158e14a0ab5c2448b93f501ba24b49a7904b21764d42705d7431ff2247c7058920a83b0374496891729b6570c4994e0bae12604c48d891701ba24b42e28e0b283a536cae18932a83b5c242e2865d3026245c06e93f5215e468c9a7904b2c123a3c211849b068e24b4b84865d06860d147c285972c0e58dc38d941ca3073e940659183055e4152c00c2ad30015d0e78397092e864fd448b5531acde159c2b7976eae875c24490865d2b563fe4b84891f304a0d0c49589210b8a48d448d860b068e0d14ba19377226260c41bb953122d24724c2c92810ade474c48a976f055a020c9bd96bf230641947b29277122e491c83a92a702e6437424d88711eb603dc4649015126942be9fa860ab0474fd47194ff9ae12146c48d5657acae46028d1d70926be3fce9fa89169c174fd4ae350b5963e42d459056499e4a3cacab457159e423c9cab4540b98f2502aba1c66b2e85614ea6d935ea2bf0a9c157915f125940561a09014a3df47bc4965371a53a4dc2a6ad2ad29a945c677391709e0b248c947868c9fcb247c49081571fc93f9e495891503ee3f9aa71d4e3122d5cc6b988922a413482449a4e539ca63c1276cced9126958d6b1a89169c4f389cc294de39bc6245ab61d6c31231567eacf891cadcf5b9c48d4f659eca2462943d287126957063bb95c0a8c3518449955299e4254a2890d4db26bd54b6a968932a49f493c49955d3a53a574a848d0911e0d5d56a1b8286a55f4abc48e5097a12e248a969d3f525a5489e1a39226ade350dcb784e738a365c22c09d5ab124555567ff9554a2e33bac8b853d5a42e246ab79d00d2de659c2957d3f5255d4ba6947867127054fee48b88832d3e5d62965c91b26da59cc9655171a2e2518c48c52d99ffe448c80492d915894fd623a93f5123150dea1b93fb125949fe3079180a28b43cc9898bd1177e485c8a29346aadf24b4ab79132a33b4674157927e9c2b51ec9dc56c3ad860214a1d91bb053e4d82ab7c76d2add59aeb84966b122d51be49687b528dd5e2e499887b2f1554be802952f1c294b66a319330ab3b09fcace527d922e4fdc93e87652d3d492613c832907854386870892a9c5b245435b9712afc332a47d18bc72c5a2d648848bc326224434a5790f322165f7cbda8caf2c1a402c882930718fa4c2499697e12dfe38b4b59931eadef245429186b92e25481648e808124095a0e49181c32705404648b891b0efa) (ReplayFast.packedGroup 6 0x574e49181bb2705548e9af9523230137fe0a6819922724af6150829b1eb1604eaa09812aa0f24643d09506aef75dec48d53d5967e2d0459b921720b557fe48b93f52bfd5d4649687210f4244ca7b0c91b123a4fd4a3e8345125a247448d93f51ec236bca1b8b630a36533454d95ff207e4d3c49489150646523413f82792ea2247c5e793d52096126c95e839307620eb473c8e7f1fea367c6ba940d1bfe3b5c7194dff925a37fc618921b122a3214494891b123a146c59a8bb512422fe49c195d32e06419c86381ed12561c946bf91c51bba3d64b2c8f86a57b24b44949751123e12746ff8323123a4fd448d92b7299a146c95e95ef2666183c49093832e0637b49c092fb1f9624648dd80d325ca4f941e78e171eb250ec8ce93e71256004485d922320ce431c1ef802126a54af648d891d0a3624b49fa95c7246a4ee4af98ed723524bec481886b10da24849c092392f1e41ec30c892b22563d32ba8c91b123a146c9fa839d2ea237fc30b862327064ee4b8192fb27015d46ba88921123a4fd4b3b8669123252d40ab81552b8e5b147ac54b5924252d48265677923a4fd4b3b5751923a4fd476b8e332cef48d4c0f982522ee57cc4369676ac2f1ad4b0b4dffa55a4a746ff51c5ad8a24649edc66923915eae48c86692ead3e1e97e93ff2c5a603c5e390f5221a3df4a008fff1bae40245948b3f16b644245e190f322163e1c63d8c95265a5eaab5cc3c906ae100281acbb5166a58b4c078bc721ea4434a578c7b192a4bf49ff8f7d2802486c54d891d12364fd481f934f2eb2596424d917128a24bdc96c8b29167e2d6ca079109268e2f0c5df90f32656442c99297df303631cca059034ac2f21c499e57abb086416c97b94911585574e49691332c0e0d0c49550bb925a4d3c85d91329ec324d4b368f610726574c48b891b123a146c9fa97ab304a57cc49455d3aba624d41c98f612cda50dc1da89172c2e24a413f8e45123a4fd448d881d25265ae49a78f591eda24749fa891b1cce398428d93db250a57bcb6756b99cd23984b5c53db9242171448d851b270242bc311861910d621b49ed9484ac2f585c1da89172cda4714888c91b232a59cc8de5617922e24749fa91951235574e49a8393239d3d8649a83931dae473c4904df7a36e37dc6f08df91ec146a6b8186992705421e3bb9086acdb24d41c991cf124259b476bc65d0cc23b5ab36d66d126a0e4c7348e67070e3984b5891cf12420d0c49583451ef246a4a6495d32e12434448c8fab298a3f3cb0b91112ea13f3eb8194831235585e7d59683123e3e24bba55d38a36246a8d4d66d126a0e4c7348e6728ea0e1c1e18e612d62473c490834312560d141ab8f7923525c24ba1941d2ba6585c95b82df1f9e245cad5970327ea434c48d908510d64af4ab651a9a86e0d0c4958347123253148e497290b2e5c0c94e838126ee5a0c9c1906705d246a4acc892d116a228445597670f425c6ca7593692c26190492355d3a86e0d1c7bc89210b8a245c9fa90af115621ac43697592ba65e22b36c91d126a0e4c8e789210cba59b428d891aa39f24d47348e6103760f2492f566dacda24744909823122d59b648e8343125624d41a28e691cce51d41ab83931cc2247c0e196172b1e497c1ed92b72d620f0c16f8fcf22d659b27e7c92d256e4e0c4889770acdb248448f81c3123a0e4c7338e611ef25c0c869966d123642147e79380acdb2474490865d250a4fd448b564da86e5d848d353c19f46509c8919331200a3e545ac91091792403c5a08b55268e2f14988910d295e402c8829307285249d45e0931322165f7c63e93092f6a54bc9e09319a01e50a493a942b2632485c5e857ff925a43c469f97feaea337cc496549da53a19749608920a1ef375c82d942924ea50ac87b57a9a6be5ea48c057e58b8a5de299fc473267d510ea218916a9773bac7728fab2eb14ade95b81eaa8d3245c7c49468aee356ac48c9771068a4a7448d94bb29aa5f941c38915125a0d1c1a194c512561e84a4e5771923a56ac48c9783123552ee49995ab1232245c48d94bb2ee25d447d593f508ee5934815838d071e59b4494929d0d520d1c19e8343068a473ca6283db07c256a449594c92cd2147caab91cb126a5fec96f902727fa5c1479897a720395fee48b94370eee3fbc3b4892d26e65feca5bd1b723855d46ad5891912364a74ba894b726be45d42a791cea96f24cc1a0929d0d5256ac48c89172ee25e4c3b88347068a473ca6295a90a3e465ca5b95572a0a24849f293e3239650f2ba8c933123640acb2695ab122e4a74ba8979311364b0c81595ab12320d0c8e794c52f0624aca6496152eea46fc8549656aea3246cad58919253a40acb26935f269e5d44b0a8f0d239e153c9de5751ab56531448c564dab56246448d96732c9a4722a0ad41d26e94ade88d9374ae9f435cba755d1a0565742af7c5d12bdd446e88d97032b56473c48c4e9592364b3449c936f1d2a12f27a5c59f1e964adab9dd36d2e764dba980c917123624e4966930126dd5b761a196dca20344047ac4fcf9f9e247a765d36d26de3cf47655597ab2e1652c0fc91d27ea4d6a88dc347223624cc09c92ad03ba0784b81916b12362474b848919303e40ac1c7838d282a435c1ee89172ea224b44888de52372477c8c693a5214e153c473967b1bea5fc2ba8d0d71232)))) (q (q (ReplayFast.packedGroup 6 0xd0c49597090a36248ca3d902b068e0e141d983b52ac650549ba90c5308a24d494793571f96571cb099361124246ecac0891f2c7e21ecaa788c52356245aaa7d709126a21ecaa789291ee61724b0388b920e23d3483d94d9267a24540fa89171c8244d493f4e71868624acb84851b16c630c4491977325fa0f6c738947b20560d1ca6d80dd207e245c496891527ea4cdca6695ff25aa571cb09934f158a24a464295ef12422fe47599491284e448c7e888170aa215348238b3516423e8c8068b29178e2d6459f910522122d549838bc3268e4c445df910d262650b4a57910b264a500cbef981b2f6a502c63c951129163bfcb0393512fa20ed4b2f81f5267a5e3c49a941d30695f4648b93f5269e3acc77f960712425f448dc891f036a3a84b8e8f5b2aae4cf4380859aaa234cb4b84891727ea037449692d50a9a2484aff8c85125234f4a6d903f1b5e240c45a889d126a3674a8897172f9a5f5c8b18e272d5e02b4050917d3076381ca594fd1ae12248c48b93f52c262484af780dd125a57fc49494db269e40aca3d981f207e0cf41ed8e7125be240c49a941d2e2e458c056983526f24194824925f06da0dacbf58fd0b06b24d41ed83af306a574a96fd02b118a185496f891f036a46a2742d5ab124640ac40e8ee31d0a536c81891749d0b0d142db95ab12463b8cb84851b20560d1cc228e852c262404bc589212b02247a742d5ab1246505449a5845ae123eac8a986693089414e6ee94311aee35d47bf836523f5540e6ee83731ae95366a6c950320f54ea60da92b69e8f3d1c2cd4e91a86e3a428afc91b22be248477197091266207484a89012a5a526c8b085b7068a0df497493a8a2bf246c2db8ee31266240440e93bd10f6247c0da915f125a414c7428725068e219a742c3431255414e7718933120220749de887b123e06d48af88e510c6414a8afc0dd256d4ea64908ed72e12590c1a395b70bd2517a771d7fb1235455e49091bb27c660e48ab52819dae14649405293a0ca21ec9bd57fbaff6037449695ab2526241c49a837d25f54a4e9499709122e5fec06e892d27ea56ac28d961312423b8c3b68765068624ac1be933325f64e0cbb18935251e06d483293a90f2e41da771d7fb01ba24b477193510e4a3e12771d709122e4fd494997fb01ba24b4ae3934f1d663e14a458eff2c0d4b7e8328615123e06d4b675293aff6037449697092bfe24a4949890725be57cca6d8ee329163e12771d7092ff6037449695ff12524b7caf985b7068a146c40e83472526241ca6d8ee3122e40fc48a980127ea614c8af8e851dfe1ee4c0389212d8a4924ab68f84a493245c9fa934f1eda412c2478f59123e446492494a327014b7ebfd80dd125a5c24aff8929122e4b7c13f980125fe5ab448a52dfaff64a4c48b92df30b20d0c4955859923e037449689070e4a570c82a5789af12245296fc3432ff60374949892d120e245c49592df0f3a6164bfb956cb0b3245cbfd80dd125a1e841cf929322be0f7cb84834727ea3db47ac96c51cbe24842e785b7068a616428d8ed7122a489c91a808326a54b7e06e892d12561c94ae19132a2bf24b448397092bfe24a448b83e32252435c156915f25be5e6ca6e892b2ade4754af95293aff6037449697092bfe24a41a395ab126a507497d92931d7e0f8c89490d7016224acbc895f3126a0e5cba1891f07c60ab46fd89172b565c248b293f50a3604b4c1197d92d9a48d2c11c51b1dae608c822814d03653afea0e92932ff6037449697092bfe24a448b834727ea464c1e489212e860e5caf9890d29b6614c40e8345269e40fc7718915300e146c76b98011d7e582475d84952cee54548b753fda26a246a813d3f522d6584a96fd0d7053e5b4cab7556daada24b28eac39f23a95feead5837d26ed472e48f8f251e5640ecbc09238a0df5c249fa9383217641babc4cf592876005c9a6556d8e4a55b2b09d82513563852b8dd45125e95f86a05962d1ffe448c5948b3f16b6602c5e392fd21ea4c3c98394032f1a547cb2c90f72a825f8271dd0ef295a3fd4ac38e3b281951ce3bb9472b0273ffc998900916522cfc82d940f29ea2efc995932530365504646932918e650aca46927528520d04aeb57db868234f4b168fff29224cc48048b29167e2d6cc0597b7179243d45e190f3261652bc5fc910b2fbe5ed482d940f29ea2efc99593253036502c6578c8525fa4c3c9839403265a517473495872bae5f6cc09523ba91a559c91d5599abae4c9a7dcc7970f3a478c9a7538b92520cac140823f27163e9a9bfc1bb079245929fbd40b288e5ad46ee8f3b18d660eaa39c87b120621ac40b88c4a6931c9c21e85b52691608e48e8ed730455a06b408ff4a3ab1ea43d78725120e245c9fa891f1dd21724246918123aa15242a685310a7651cc43388ed11ca41da9d4c725120e245c9fa891f2ade4ea49a88eef0b921234a1b877727ee38548ea937f0a921534298853b20ca51cc92388ed10cd4e2e48c82a701ba4e2c7238fb8aadb581cab7519da91a575ab66ced70cd2246449a83c907c60df482f96cd248152dea5b903cad775aec9784e6d9eb246ec736564fac9e35dac09d10f263e604a93fd27f26dd5ede88497b720354bee491941d2705525e2479496a6670cac48d95ff12513e1e48e91b3129a49928e2d065072e4ef29b8d3711245) (q (ReplayFast.packedGroup 6 0x22a444b8d9d22ce35fc1a09799126a3fd4ac6940d1bba5b1c3348ed70bee17942f9892117f22ed495b8341208e52445628935068632d44959709068e3a147d2923f18622d8cc228f07125a037494790c3036a4ed4a439359123e2f3c4a48915200e5c2428d8fa9122d401e7d18bc721ea4434a5792170a6a5c2428d8d3f0b6a152459a92911d6251c454d9006ad8f5c247429845125a3c1c28d80dd2262489abccc0dd2e125074bcc9242a2cf459c48097991269614ec228f07125a037495b8e851f4a5c2428d9853068e04bcaf289210b365c94c228f07125a0374a0e81b5126a247c1a196c7212a480449493f326d95b1e783892d01ba50dc84896c726da48e449486d1271d614ec228f07125a0374b81869d26ed5c96c228f07125a0374742880f10422274a778929068a4d5c9448fb704f6245c89891ffae124fd41a1892b1ce60d0406e8fa5068e579485b93db1242555ca7391f312924a3ca0e81b5122a47fc81d89350d6e3d7cb6a9724b08b3a147d298451246614c8af94151269457e7428fa5308a614c49194151d0a3e94c22985312464adc4818e851f4a5c24c2283450a360d1c8af95e5124242dc913985312464a3c0da891f2c7e21eca3998170bca245c84988c530aa41c2a39d70928e6245ac0bd3b51fe23d04c0b515fa262614eb848e851f4a61141a2851b12460d1ca6d80af122e40fc9fa891500ba24acc298903126a50748af96132bca53041f1515fae1224841e483e322c657bcae35853868e3a147d29845068a5c2449194db207e245402e892b0682245c9fa98530846105c9a780af01ba146ca458ec122be205c4078551292a579485b89212aae4b7c49c87b5126a50741e493e2a5bf158c2af9070a2bf3a147d298451246536cb84891727ea4d3c81f891500ba24ac06e948b1d82457c6bf8347068a0d0419e98530846146c96f83e323265304af290b712420f241e78935300252743da93811daa3a5296fd7090a36571cb0998252bde4b7c4905845868e5c241a2923fa55a48fa742cf071d0a0f8c1a39709308a536c06e8917125a4fd4c29934f068a39cc7c294c1291e24d4a0e83c912425d0c9408ed70b3a15bc838925d06da5a1ca4591c51d824f743db9806a91f3a14c22915f1ce60d141f1970929b640fc06e892d2bfe24a47c294c127b62b145b183411afe321448b93f5269e614cad58c311a7a2a6c06c80d323260d1c6d795371206522c3d48ec10f6a601c4908bf929220f241e78ff5291e4b347b498011b3a54b4a4d940d298656346ee9811166a525c5da98030b3a3b4c2b1855f20e24e02a4bcfa32016509c891900d16b244245e49105260e4cc48028b3f16aa4d1c5e29311221a52bca0193c12a5e45147fb93252216379cc0d97df23f6404ac01c3cf2e124fd4c0185f726a6493c8dc819f034a41348b78f71292d6006b84891727ea614c06e892d29b6240ca4587b5269e3b047fa948f259a39cc9ed8ac5068e601c4909491284e448c5fc87af0f5254dc1a18cb516c6108c20b95ff190a24a4ad58c31207e245454d9801234647f41b69331166a35d4802900d167e603c5ad97b720162f2488293071d362d342cd8b55268e2f14988910d295e500c72292ab242a3b7429b8edb123e481ca539118a557536c06e92ab193e509c8918a9b2662401459a8b3f16aa4d1cad58c312e12245c9fa8d3d125a36bc590907d20b622bca14927517824c4c88597df2f6a32b4b06926f264a606cbc68c791bba4bc47c592f526524c9c5e8904b2eb24154b03870126793916b2c95871eb23914bd04e9b9daa3b64452907ca91f39cc9ed8ac501ba24b4a6d890329161ed4b84891727ea614c1a3934f1d82601c4909491284e448c5fc9537068632d45b195ff190a24a4ad58c31207e245469e8a9b01b2034c6d78f63291e10dc85b85750ad215cc74d8b4b20e23e3c7d18f93201640147ca8b5922122f248829307293a60048d191fd026e0db483e900f166a47ec6ba92b31682503ca14940121ea4d1c93a910d178a2f04a5790f3265631ec8859325192a5f7cc0d8cad2ae631cca05960d1bba32346548e1f25e15276a96949b2929530673989172e124fd4c298423082e037449694db269e464c1a397030b62154492e89351206522c76087b5259a10dc82c892123463eeca60949d123d468e06e892d0f52240cb84891727ea56aca6d9383251e06d4905891f11ca5d6443691a2a98354b4a4d94c0a0b33b5c82c525dab5650749c1515fa9b656ac8af8935283a0df49c158459ce6611489893db24ba0de4ad59376b08b0d0c4958e85068a39cc1f19193068e5c2495b9131308a4a3ca0e893512064f6c9b0819f12424a04af28ed723a65f542ce92451f5e4ebc79f53dba7b65c22742d5ab12460d147428e712a9e38f41da9415218a24d448193569c7b38f4ba1954f2b560d147428e7112465c24a3d902b23563f2c48b909329b2240ca0a8934a9b34d84491892d24ba53bc1bc90c3248146aeb8493f5122d38f6b848e3d27ea245a71ed54f2b560d147428e712e12146c49183db28f640ac7e5961322a64d844908e3d237606d4920837906da49744818935074e4122aa7d5ab068a3a147388923256e553cad583451d0a39c4b84851b124640ac1a3941d235606d44909131308a584a8d5c935123e493c8d58916aa9f56ac1a28e851ce2) (ReplayFast.packedGroup 6 0x419c37b838127465284b0b8f5a9c7761144998f072ff635fc73983452b5630c406e892d1a7a5c24aff8c8526664becb5f83e323260d1c49493c904fe4dec8328343125632d448b93f52b864d7c9a78423082e40fc48a904b17a2247c1cb8daf1b3e3fd4a0694cd1c262d2c1a0833d29523daca13839d1eba561c7c990092ce22d6494781b51536061454292f716c6603c8848bc921ea2fdc88694af16522d04805930f260e500cb728b55268e2f14879910b2fbe5ed44908ed72552076c49a953701b2034c2c18b35285249d45e0932b264a606ca058c79195e583470887b91d76124c9e29607226613dc8338ac507024c9ca5093292c2e60dcaa08f5b1bba32ac7ba8e3b20a63d6491e8bb49c23158449a95372c6e52ac3da978d1c215b964908ed717ee24d4a9b96e50b3a165c9e685b1088e10dc93b8ebb29562cd49a9893901061ed49298e11a78a377442d8d749c2761144998f072ff60cf41a0937b123e0e747ae8397126a0d0c4959065279209fc1a383e32326037449683451ce6381caea8e0d1c26384492d821330664a3c0ed819d0702248476b859d0b2e4f342d884371d7624e499d87b5278960ce48f938321b25914a528ed73065412eb8489171e0e0374496984512665fec97d95c3207e24549fa934f26be57fc4949333279209fc19e8341068e0d0c9bd96bf07c656ac1a28e732096582424e90bb27065134b8193db1dc22484b6291bb03463d64a1d93e726a6007c00b81731ec142eeb8493f5269e12741a1892b01ba50740ed8187126a5d0c85d96c5237606648338f59287638141c0544dae12245c78380dd125a4fd4c22893325f6570cb04904b269e4d7caff892926664f2413f833d06820d1c1a196bf2b560d1473993832e063b84490944d2d8a3d640ad91eb1ec33d847ae4ee1925a24ac24d960708464fd4af28ed70b8a10dc770860aa89b513449052fb87b66114b8489331e0e0374496933325f6076c8ab916d2e0639cc48b93f51c2a57bcb0983852bfe24a4972837923da393493f91352795455e7399709122e4fd4b0989211c2a57bc1c1838528f6037449695ff125250dc7b083ad04f24d3c81f9157237652d424e8915079a0f3c9f28f5d2876531a97dcf07308a24ccbfd8e732e12245c9fa9613124252441a2902b28f64cdc5628bf907065dcc06e892d2bfe32144948d3d01b2034cad58c3115362d8c6bf8d9f1b5e4bec9c189351fea06d40db9537281a247c90d92af2fb64f54a1b8279207e24547c28fb928763dd4bac9617288e411c6ee8b35292d4f561a28b632ee661144998f072b564bec49a80d301ba5fec7399709122e4fd4b09902b28f64cdc5628921270606d45e78c31123e485c54d80d9125a57fc90d8d7f1b5e367c7fa940d1a7a4ccc4948c8507062fe4a4881b72a6e509c8918b2926624f54b79980f178e43d488694af16b65edc5e190f322165f7c8b68e152fb602b4af783db272648fc6ee8b351fc148fe1a18cb52f6a35d4a56811d23f631dc6488caf2c1a48fabedd8452e1224cc78397fb01ba24b499997db22da56ac6188e73122e4fd4b098bf912424e0c0da8bcf2ee60d14815947b266e2b14a4894272246247cb79921716522a6c90d933127aa2d6cbdb8bc321e6442cbef95ff190a4bf49ff930716c6603c5e390f5221a52bca018e150b9236bc6cf92fb1fea503449a9537036e57bc1c18385125234f406c80d31afe0f6c1a1892b196a376c0cd91bb169639345aa9347177e4cac992981b289237746ba958d06d65fe49e58915226a3b126edc343196a24ac61892fd17f224849c181b5179e4ffc9838ac52922509c891891f2de6603c5e390f5221a52bca018b2924364cc49ea8b5b2f6e2f0c879910b2fbe5ed4996892d2a6e06dc69e8d7f26a64e4c6ed91fb18ee3244657960d247e35d41c08ddd20ce60348378d430eca1db4a29931aa47f4bf49ff930728064cc482d8e792bae2d549a38bbf26564c94c0d8c73307632346559053265250ac93a8b3528515f6ead58c311e0e611449997fb1ce65c2448b93f52c262fe44909383036a2f3cbb9834516c640aca3d9337158a5244a139123123e5bccc078bc721ea4434a57921716522a6c90d933127aa2d6cbdb8bc321e6442cbef97b51b5e367c97d8ff5281a037449689352a6e06dc1c295ff190a24a406c80d31afe50dc13c903f237624549a9805d00ae32d48fd8c77192232bcb068b352fb56116c22892d1e0e0374ad5923f06f24dda91fd7092b560d1428d923f308a3c1c49680dd1d0a3e941a393571f6e50dcb92892927e209ec8ee90b7036a43ec49050b7ae12526c28d924124865c0c3348ed7216e526497591f2a3bb5c24c228f07125a03741a2851b26ae0d1c742891727ea5c944948fa5123e5d0c8ee95d12f324dfcae355d1868e3a147d29845125a3c1c91f95ab068a03749ab89172e12146ca1b93f52e4a24a49f8891f2ba2569ca4d827b1f6e4a2449a887b249e47fc43696430aa25cc4b6a92250c1a427aae8d4372ba23ef4bcc8934ae4b245c89891bca47f5c241a38e851f4a0d1491f98451e0e24b406e972520ca271c49a941d2f3249041ed836d20915c96b849725102e146cc22970910d63c1c49680dd068e0d0c495947712524804848943726f15c96b848345068e3a147d298451e0e24b406e8daf2e4a614c815886d1156))) (q (ReplayFast.packedGroup 6 0x24d46d7935f269e40fc9d2935128de576c2a8854d084644d43dc87af0f522c8474a97212aa2478c83f891f155638546ce940d261a2b143348dfb279d4c366428fa32c5a2d648848bc9201647f47ff912316522cfc998905b281e4d1c5e29311261e4c1ca14927517824c4c98594af280624b49d287a9122a24a4a9b8d3d299e478c7b68eb117a23d647c7932b2ace3904993930d03e64c8cbef958d3036404c6ee4e15a82a24d449689170eee4e943d492132e124fd445788a5267a5544a678e151eda3d641cf96ea9d2b246c40b86ff0e0252542cd92df1d293856b84891727ea505449a9551299e38547b695e6a937246c83b892d2936245c3bb9845055e24ac156829f21ae39ccb8493f5282a24d4b1f934f224259ac81f9333274a3a3c2118929122a1ea49ad902b10da533c8f18f6d123e3d641cf934aa6b7505449a9709118a419443d891f294e4d6c0da904d22ee050c9dc535ba82a24d449693a50f7251bc9a897091242584c76b963726b656f4af59617267a1c0487f563f923641dc49689170eee6114157892b21ae39ccb8493f52b56505449a834522624ddcb1f88c510f621e448f958112423b5c7e7860b21a659bc2e796172c461904321907b1eb61bec9d1563fab564dd4947891b22620d14c2282af125639cc83b892d122e5c24435886d2c7e56047ded41d1241526e48d9077125a245c3bb984521ae5c24a0a8935231a526c9de886d1f7a248476b909d2b7b4e94a6788e711c256f27ded709122e4fd448d8ee3308a0a7c1569077125a1ddc8c69415126a3ef49de906529b62ed448f949b2bee36bc7fa8d9d281a458454d91fd10da4b6486b8e732b5630c46fd8ac520023b5caa89234a003246cc229001068a2d8cc2d4dfbab5602fcac054db923e06d40a1904cb0b7321459a900d2986616c8058bd117f24ffc9838b591236611414f82ad23fa52449989005167e5edc5e490f5221a52bca018bc321e6442cbef97b5265a0abc65a892b1afe505449a9077125a54dc69e952f264a606ca0596b5195e3dbca2e5161922e246cc229077125a1ddc86b93509dc73b8c4998917123641dc496877722c26112a0eced721a541de1539844aedf24ac393843d23ad58fea0a8935123e21ecb84891b2c7e5dbc7a687af0f5241daa0ac91b308a0f7ca0a4fb5923641c47da5415a82a5074ad58922a82b246cad58923282a037449689172e12611415680b129b624cc99994f327065c0c813937b2d7e0e5c6fd8347202a247cc119742a9b756ac9c194152e1256ac491891727ea536ca66984501620ab414f80dd125a57fc1a1892b2e0604e41a3836d25f65e448248f59072e0e4c48f97432f42608ec119838a04f5c2448b93f5204e571caf79856af233674ad5892302725c0ca0a9709122e4fd4a6d94cd308a0ab414f80dd125a57fc739834312560d1c1b697911dae411494098310ade41c497d904920ca4de49de953112065a1c48f8e6d2b1d412649690491f3e240ca4552fb86da4bec71f8e4308015e46ad5892302722d8ca0a9709122e4fd4a6d94cd308a435c1a1892b2f22037449695ff125202c4156829f1a7a30c465a89212762458c91d97a12bde5f6497d83a31c7e5ae2beccbf92e1257fc642891727ea36bcbce8f59123e2f3cbec921722aa21b481a5415ab56505449152fb86da0de41bb93cb1c8e393420057fb903a35fa8f0c68923c14c5e49a8903262d61161a28b631e0e611449997fb1ce635fc6cf8daf2e12245c54d95ab27ea30c497d92b726ee44c4a0a905d126a3fd459a940d244e24840da891f242e5b14815947b070a385499b94e7122e0d14c228f0712665fec6bf8e7316c62a6cad58c3125f64ddc898970920ba505449a8b351b5e367c7fa940d244e4adc49081b5123e485cb62902b28f64cdc56293f51c2a0e14bb9921b179e06e409d927f0836109448a938b2ff23f84a8154e7ae12245c490913127ea46eca7393611292245420d927ead8b24cc95b8921036a247c90d8bcf037204ecb8483e32d7e4f241a196c5033e0db49ed892b26b235d4562943b253e37749698bb512520a047f05227ae12409c76b83e32d7e4f24913834727b64d848a98e531c6b38d48bc52fbab5630c4b84891727ea2a6c1a28b631e0e611449997fb1ce635fc6cf8daf01a6036406e892d1a7a57fc9998929190a4bec1f196bf27924decae18341067a09fc9af94cd269e40fc7b58423082e2454a13904b123e2f441cb839d295224d47fa8f5d2a6e5034ac38f93201259c4594980f2016384c5a58b5922122f2487a930f260e4aa48a69383166a5c0c1b68b3f27b635d45aa8ac51bba4d1c82d8bc5285243cc93a930b178252bc9959403261a5f7cbda932d2bd62ed4c21970f23f647f402b8e5f1cb642ca954d5ab18620d145b1984512663c1cbfd92fb06820cf4825891f29525c2406e892d26665afcaff8929279209fc7b59427122e570c81f937b073a3d74ac38f93201259c4c0793f5299a4d3c9af8423082e384c5a58b5922122f248058bd121ea4c3c9838b291b5e367c1cb8ff5281a24d448a8343196a24ac832834707c6464c6428d3d153639cc6bf928f03b606d40c2892117ee2a1476b910d25ee4aa4a578b4128062d549a38bc521e6442cbef96e51c764f6caf28ac524d249d45e0932b264a606c70887b91d76124c9e296072266) (q (ReplayFast.packedGroup 6 0x5244a1382ad053e245c8fe8a9b26624024806980f2cb248b459f8b5b2f6e2f24805900f281e53d45e29311261e4c1c48a970927ea241c4818c851b5e3fd46cf940d1ce635fc157892b123e2f3c90b960921e64be4b1b930b24ea2fe4a578bc12216500c99597df264a5ed4c0d932d281632bcc098bb52ee657a4a2e581392363b8cc2282af196a505449a82a7125a242c6188b352922509c9989009201a603c9168b3f16b65edc5e4900f281e53d45e2931121e64c2ca578bf922165f7cbda92f924ea2f0499593253036502c657960d190a24a46d78ff51206367ca0689071afe54dc69e97b930263f84a158de719564a4a8ddc91b1dc6611414f891528760ab47ac9659122e47f4b8493f523762a6ca0a8935054e24b44838903126624a41958b63190a242c4918e73055e24ac9d49131256e460c48f97f9251e5824b1b8bf906825b0c334982523964302b61cee3282a24d448d9845054e24b44858c31166a5244a13933120124034c07922d167e2d6cbdb8bc91246240c9d48bcf21ea4434a57891f242e4bdca0794f5178a43cc88597df2f6a402c98793072806241c9bb813b256e06e40db8daf1fea367ca068d7f2a6e0abc65a8d3d158a5b0c97c805724ea47ec5e08c77265632449928caf30365834639983b191a377465590531aee35d4994835d2b314ccea0a8ee3126a246cc2282a7125a240c499970926664f2448d83e130893b8e7718f06aff75fec6ee50f98e4e43e2771cee32cd65c2448d89171ce6526ca0a89351afe3c9c7908f792e2a3ca4a23926b12520d145b192d92a5a417483b892d308a0a7c15691fd055e24ac86b93f52b562a6ca37935f269e40fc9d295db0846105c48a87b9294a58dc49097f9101e3ed49ad9239223221b448f94cf073e5b4abfcc915123641dc4968c851e52505449a8f21288e5c547bc8fff308a0ab414f8e731afe54dc69e8c31166a3fd46d78d9f2ff250347ac8f6b28763774b2c933125ee40245948b3f1f963cec1a096a8ac6f3b5cb1b56a9a3760554b548fc29e772cd4b8a962d301e2d6c8848bc92016503c9a38bc526224c3c9838f791e423c9ca0a8935123e2f3c91c90f31e764c2c63594af280231ec64a932d30862ed41a095e91f855296a52975a9f972cd448d970920565dcca3d83832c263f2c4908bf9158a575c9e052d9966a58b4c07900b190a245c48d9845053e0ab48fe8e73282a24d483b892d2a6e34f4ad58c312e124fd454d8ff51b5e50dc3bb87650eda24cc6cf933325b250349e48b291bba40acbb9947b0706571cb098b3f178e3f2c765892117f22d6c562841b29225edcaeb910526622f0c8a293c12a5e4c1c988930b2216596499294af2fbe3d64c0d94032f6a31e488b566b9236611483b892d122e59ac3bb97cb126559ae48d85b10b6a5c0c59a949b2e2a58b47949415126a3c84a238f791536245c7719845053e0ab48fe8fff055e32d449590d71afe41dc49695371a7a56ac618970927ea3fd46d7952d2ac64e0c06980d9017e02c4b35934f266651bc9af903f274a4d445628aa9125232147478347068a0d041f08e450f72419c89194ab16c648b480792f912720e04c078b3f281e406493a8f63086e386c8058b5b20362f145e091fb20b22f24988931312422fe4987910d221606d4aeb9307295e5f7c5e7932724de5004bda8c7726464c749948cad2f1a58346ee96baa937246c7719845055e24ac156829f21ae41dc4969709122e4fd4ad59415126a526c49992792e064ddc9c180bb2cd64a3c999946f125216d42d897cb269e53349af903f274a576c1a383e11d1e24543dc97f907024dec49c8f591cf2419421b8f6d2f42535c7b797892c2e48447a98f5eaf9724b41f095c2a4f3526c499891b122e41dc496984524f20f84ae15279923661141f09278a5274ca4829527992363b8cc22829f055a526c4999709122e39cc82e9077125a5afc7ac8f6d24f2505449a929327ea5824ad58c31166a485cb168a9b23fa3ffcbe5974329224cc48048b29167e2d6cc0597b71792402c5e790f5261e4c1c6d78ff51b3e50341578cb51256435c6bf95371a7a57fca37935f269e40fc9d294d7190a108c20b849b2cb20d14b0b972125ee2d8ca61941d2702503ca7a942917f24fac5e29275221a20a48798bc1295e5094885932b28063fa4bef932518d631dcc0d8c9127ee60eca80903aaf9724ccb8489171ce6417483b892d308a0abc49582ad053e435c9fa9415126a5f2c49097011dae38ccae0937b2e3258249af949328de108c20b9637ac6e59babe5d077125a24ccc2282ad053e5c2448b93f52b5656040da80b1017259ac49490272f9657049bd8f59207e529c1ce817f122a4f9c00b97a0a4f3526c49997091236245c739905d20ee24b4c2282ad053e4fd448f92792b825d8c1ee9613073e5424bce5279923e526c49997091236245c739905d20ee6114157892b055a0a7c86b93f5282a24d493c8f251e46585c93589292f963d647b694d6a4f3247c49989171ce64174c2282af12560ab414f95ab24f202c4b358929068a5f2ca0e8f59124205540da83df22c549e693c95811f795c8690a9479292944d640b92df20d624e2a4dcee312360d145b1949b102e41dc49689170eee530c410892924266114157892b055a0a7c86b8e731afe56ac618970927ea2a6c59a94151fea) (ReplayFast.packedGroup 6 0x4ccc1a1892aadbb5314b6e83450bee5aa42ff85ef0bfa3bc477a90d7232e419481991392c860d1c2ca9703253a4e0c947929b07ca3f24b9992c112415b761a285f72d5240cc2ff85fd2056531477890d72272464c1a385952e064a749c189172dba5e149a756dda1425852bc2d4372f095d761e6975d1eb940ce491929d2065421e49695e9210d5cceb999246ad5317dc2ff96a922920d0c49556a9ad5224cc2ff96dd2e5239e449657298bee17fcbb38343125539e6a3e891aadbb5aa42fb85ff20564f24499832b2d92246c494911b1de15aa6b5488a910da21ac45585f70bfe17f4b6e8e792d923bc48cb8347068a3c4cb94916912424b04baf56a991565b744914e79a05617fc2fb8e79115221b445585fd2dba5aa449a96c906863bc48cb834723920d14495905322d2165c74e8ed1122e4d3c9af97591d1e598c2498ea5123e24e4960974125d22482b54d02b0bfe22acb6e85f724e624841a1892b28925dd4b549059123d5aa62ff8f88a4e749cc895892d30275d9c4954e79a4c6531477856ddadba246a82cc5f70bfa5a0cb8191c8a54b247481597e12ef2245409492a4a3835324bbc91c0af5754a482857e1a05617bcbbc93412881601649689170eee41a4bac5845b08a6012a4bd845292d3b8e77198452fc143dec2290f71dc54c66c229318aea35d44771533fa67e3b8abbdcee3308a5dea999d3332f55541e9999506aa5f6114a9753fba7f63b8a6facdf51dc549f693e8ee29c5b38b47715539aa723b8ab7bd6f71dc55ca6b948ee2a28b61148a254cba666532ababd3332ead5416a828ee2ad3f5a7c77154c5a98a3b8a93dd27b1dc5534e99994d2a4e749cc7715491a4e63b8aa1fcee3308a50fab64d6c91dc544ee89d8ee2a5db61149768ee2ac974cccb255653aca63b8aa95d52b1dc53f267e48ee2a1333b8cc229098ab633b8cc2295b0ae575cac7715463a8c63b8abc1d7831dc550b6c22942c9f2361147c850bda17a3b8a82dd84520b54016c229004a2476114891524db08a4932bdcd8452f715beeb7d8ee2af935f2477157c7af8e3b8a8bfd17f1dc55d9e9999766ac2b4cccb0a5775a6665dd28cfd19f1dc5438e99990e2a6cf4ccc9b35713ae263b8ab88d7111dc55c2eb858ee2acc74cccb315679acf23b8ab3ad6751dc55aceb598ee2acb7596c771563da66658f2b0fd61f1dc5409eb0f8ee2aa3b54747715621a6665882abfd57f1dc553e6a7c8ee2a9734ccca5c551baa363b8a75ad3331d69545ea8b8ee2a63f611498f510fb08a443a97cd84525f14cde99b8ee2a54b4a9477152d1a5a23b8a94cd2991dc543368668ee2a39347247715149a6664522897d12f1dc5441e9999106a1b7436c77150fda66643f2875d33321d546ee21a8ee2a94b1e8c77153c3a6664f0a851d0a31dc54eb699993aca0a71e6c7715449888e3b8a834d0691dc54a5e3cf8ee2abd31e84771553788ee3b8aa1dc9971dc54bde32f8ee2ac7711bc771522d88ce3b8aaaac4731dc53dae3348ee2a94f1304771503f898a3b8a9bec4cd1dc5584e26f8ee2ae1313247714e7389863b8aa43c4db1dc5465e9999196a6d34ccc9b44ef1a6664d9a9b2d33326c9432eb069430ac67245c8f19180b0833b8c496847708ce6104b4f5779aef22472bd4c917084a5ea288dcee3122e1094b2955959dc64ccc3349594ae874d04ba157c1a1e25f0449652cb923a5324b3991bf23664d0448f9657095a4b2abb8c14720814dc695693712ee2446a9b8d3711dc553de48f8e0d29ed446e956911b2c66246aa0dcdd528361cc288dd7032236432a781d33323023c0cb318ef126cd3abe75b8eaf290d505677189170eee587aba1c5c5208152dea5b8934a7131ab44229388b08b4ccc5614ee3a6662462c02d62d301e2d648848bc9178a4c4488694af201644149839401177e4c4ca169804a45750dc256922aa667245c99989212d42246c7719845053e0ab4ba195ed17ee0a9c4969415126a242c4918903126639cc61889c3055e24ac86b8b352e124fd484d961312523214af995c306564df454d903f073a529c7b58f592aaa2454b2c8345201a48b45b1980f16b22cfc805910916aa2f249a39105178a4c1c988910d295e500cb1d92b726ee06fc0e08183030e04ec58f8bd125ee43cca14910b24ea5f7c5e0932b264a606cbd0891b1dc661141578cb52f6a502c657960d053e505449a82a7125a240cba1890712660cac485937d28760ab47ac8bf71b5e3fd46cf940d186235fca9b8d3d2bd24a5c5da9449013250ac99495411956414ab1dc91b1dc6611414f9415126a0a9c49689032e8639ccb8489212c2624cc195937d28760ab47ac95f3073a02c494b97a0a6673b8ca0a893512366114153892d120624cc4e182af12560ab414f90d72e124ccca1b91332c76419c38d8727068a24a413c891727ea4d7c9a7903f082e52948dd834112363b8cc2280bf158a505449a82a7125a242c49180d901a60a7c48a943b055a3d64b2c891723fa5c249fa8a9b120e240c499892906560abc495834516c61c9c38d9067204e247c5e79491242e5824b8185b107020d1c49c83e1086e57cc82c8e7930265e84af48bb4a04f246c7719845053e50ec1568f59054e24b4a0a89351216248c4818933036a409caf9839d2d5152467719415126a246cc2282a7125a242c6188b63166a))))) (q (q (q (ReplayFast.packedGroup 6 0x378a7a3cf411e8d5dbe79e854b0a8e0d1c1a1859b2ede44d2771d19b255a30c476b8bf91ed62edc97e8f3d102e530c490891d068a2d8c7d18bc7220a4c1c4918daf287620746bf8821190a24a459a854b0a8e1534909891715363b8c849931705ce0a94171829b05420b6c69f892b196a47f472e95391ffe4cc489190052a5e403459f932516b22d54bdb981b268e2f0c5df9311228a443488594af2fbe500cbda940b265a32bc95988b91b3a546449a8ff5281a5ad47b796490a6214cc82d891f17a245440a181b521325234ab390d92f3e3d646f78f5d071a4992a8cc91d102e3cf42a5854712420f240dd834706820cf42cd92eb2e2e46dc0a58f5921be3d741d18400a5672edc5b18fa3178e2a6c7ff9123201a2d64a9c9331200a2cfcbdb8bc326224434a57914522165f7cbda952f264a606ca058caf2c1a321497e9105260e500c9968c791cba24748d3935f25663eac1a0957b2a3256c482d907328f250a47bd96190b3649d46548f4128565e546bb93291bba550497a982b1f163674978838707864a8cc0e8ff4a62f3b8c2a3854b102e2084494919b255a50ec76b89211ed624741a28917047e248c5db8bf918623cf4a61854d06824c5ca25906303760f241a3902b070e166c9759717236e4d040a581432386437c48f962f08024e548459373309250dcb788f7526be237c89453178a9a424c4108929047e2d8c40b854b0a8e24d498b827b071e0d1c1a183e32aa6166c4959193122a3d04b0f9555282a228c459918125224dcca9d91daa62f3fd449a881d068215348498a9b104224a411f8daf1afe205c9098e5d262e50dc3bb88b911664dcc6ce96d5281a1ddc69f8935166a5634abd8ddd24a2247c7a6cbd121314946839921b2ef649447a65317a12639747fa8935153624a411f8daf234e4d7cb7a967b25663eac48a83412b1a57e46ce940d1bba54648398619262e486c69f977aaa33247ca9e8143036a5462abdd2172af557e64948281070e44e41e195f92eb9424e3b88df49dc7151c2a58817104224a48cd92ad28763b5c4908345122e08fc2a695811dc6424c8f79817068e166ac0bc935123e469c310860f0c3241cc7a08f55302e4f14481935728d609ec6fa96d4a3df4fa44904ee38a8e152c40b882112524ab4a1d8ed712423dac48e8345122e248cac0891f243641cc5e78a9b047e2edc5fc8c311b5e3cf42a690d7054a24aca3c859b25d63d5c7aa91d71dc65c5c0a691ef25aa1f34a4393a31e6d3b8e86b82a5125651e440b90730a96151c2cd8f5727423d046bb8f551e7a5254b0c8cb5054214e490b8b63103a35fca61882112522cd449a8ff51db234fc7718ddd281a36741408f9b256d3b6649a887b12065dbc76c91d89dc73ffc8918b29167e2d549a38bbf26564c94c0d962d16b244245e190f322165f7c7d18bc721ea4434a578c851dc61adca1f4f9b926a21ec7fa881720e6152c2a382a5125651e42cd8f551e823cf4a618b631f462f1c87a910d295e2cd490b962d16b244245e190f322165f7cbda8fff22462ca459f8b55268e2efc99593253036502c6578cb52c1a0a8414d88211252207411f8d7f190a4a3c9058f9b278a240c45a91f11a7e36741a08f592d665034b2c8f909f3741cc49a92c9251e435c15282a1125651e42cd8f411eae3d5490593a1278a240c35b8f9aa337152c2a391c89baf375c998919b1fed4fee49693fb24fa531488353fb925a4fecbb3834312554fee49693fb298a441a9fdc917125a4fd4a0a89151f4a5e0ca64953709523eac3bb969f27f65ef47dd89352db615248e456dbadb65c0cb4196eb135a5b5abded78329920e1cba190412f7a4eccb6d817b2b695ef62a491c89f4b245ca9b93f51f561ddc7d2910727f65ef2adcd5b9135a4ecabded0ed21a25ef2adcd5b90c613e967d294492e4624aa788c5c52d5242ba79bc9172a6e478c79b969eabef1904ad45633922e58cc3b8935e9e6f1da48d35129a45a54dca42513da27a248aa38c3c920795f06be0947112694886b499220aaf755ec48f5015aa8260aabcbd797125953567d59040b02b19048cb532fa0563a42981c8ab26e1589ea24834312555e0e48d9783123a37cc4999371122224b448d83432c4d547649595e92a39467e8cf93ac9fe73fcca3e5021a662416ca14927528564cb49949541306e32ac810951f2cb24c7ac15cca530564c0c6a1932f1bba50347fa8f3921e26052a2fcf4928bd37ce9568df3125a5354be3d7672f4553566f9892d122e4dc448d94d5122a242c49a8911070e5f1c80a56b181fe5ac2be3c0f722fd39cea24955a9f43108489756ddabd20d0c4955033922e5aa62fb96a9206617f49b896dd251e4e0cb8191c8ac27584c7d0561d901e246ab6ed6a90bee5b749b885fd27065c0c8e44ef5a0565d14931892b28923bc2b6ec5f72d5240ccb6e893310da17fc8158ef52c3a4b244908e7324c64f0ab0ec9332066587449081bb2576482c4728934ac3b24cc8198e7322920d0c4954e73ae1239cc94c961d10f224d277ac5f72d5240ccb6e893310da21ac2ff85ef20563bd449097c7038624d489490dd2b6e480c94c8f372bed44a68c992631de25124894892aa143248486e90a125313a5e49097091d2d5f1e490891f248e478c24d97c71e2258f277ac5f72d5240cc2ff85ef036a247c923848d0936) (q (ReplayFast.packedGroup 6 0x146c7b59115286e3fcc8dc9783206642549bc96c9126a41941a383412b5245a4b41891f122e42bc78895ef12425c5c8e79142a15f42bc48b56a9922e4fd48a45115af06248a8dccff31266245c9fa94371ed6146c8dc9285068a589c88a935ea3730d1428d8ff31266245c9fa8f6b2066182ca1b9627222a4d7aa59d0330c155d2eb81929d03c55a1676b9684aee35a4cbb85295aaaa4a54a01cfab27ea3f6a984d30928065d2c63d5299a532465a725ce4b032d42b68568916ae7f3eac94592d10b2959e676b93fa9d7b3b5ca24964aa6e3245c65a892b212659ec8d394552f825e3284bcf6b22d14dee9bd9097125a245c9b8877718624e9475e96792cf6424c8d39081123a41ec852907f22e25cfca598387237251c44908ed7298a4da2a38c935037651c2a59c92d122e1ddcb3c881d26be3eaca598d9d254659b4bd0573fa6f624b448b8777274a3af4849908122e2469c83f967b20f64dc4618902b115e3674a59c817101e530c8cd8b21284e448c594892d122e1ddcb3c9415122a4d7c7d58b35167e2d5440e90932cf65f045db8d3d10423214494834516c64d1ca6293691b5e3b5cbe6892117f2611495f94b29d7b153c2a883451d7a50ec8e45613ac264d3a75ecebd113240ac48b8423082e15442a7937b125a1ddc9d293511dbe505448a9097102e203c8cd8821103a5cfc8e496a91dae0d044908f87123e5a34a9b9609226a0d1c2cd568da0563e1c48f93a526a23b7c48b892d2d1a3fac43a94211baa5694a5c9758ab4b24b47d5922d2b4a4afc852893521be0f249ca4ebd8aa2153c9bd892d122e1ddc9d29351282a425c8e4943b1dae3dac1a2834112423af47d59537245a56948528935079206ec81e939523723cf48684ebd922e108c2a8854f1dbe205c410880f103a4d949a78ebd20fe4cf474a941b1fcd4dee49695e9068624aab9fc9170eee24747b5851b27ea59e488a9234ac37586cb9f568da51e06ec0da94ff2d193cf61e497eb21bd3a5ea248ed729053e76407907120a23e742cd856b24514666b9d936ea16b2c8458f90b5233149f64948f2d92660a049e44f2fa51e4b240da8ff0ab4b54dcad253ef82724fbab9dd19b1b3e24cc2a692132e7620644098f2f12523cb448f8bcf122e5e0499b921b1be630c49e496bf153650dc13f8281234e24b469e860f0c321234b3c927d26be37d48138bb71eea4b44be0891516c655344908bf71dae5a84bbd8daf1d2e5f32796c9172e76466c4998f2d1eee3cf42a5854d24265e048c3943726f60e74b3c935f1d923eac93292a312423d7485e833f12555ceeb9d92130a9a466c48b89332f024f24968943726bd5cee909854d0a8e152c79e919b2e76245c95689332f024f249bd9437072e247c8398f4b289224ac8d3860f0c3244ac490945f2b6d4ab64999781255a50ec76b8f6b1246248448e834527d244ac83193c9068e24ac86b943705c6166ca4a953d234e4d7c4968ed50a7241cc93e8491290e4d2498091b11eaa1e9c9d1573bae76245c764d19b12665e042a6921325a24f24a1b935eaf0340ac1c39336ae775b24b9d554d9eb25a4caa6573ba33624cc79e854b0a8e1534909973b1dae3dac490891d070e4f24b5f97811d9224b4140973504fa24a448b8f59029a4104b3a9693225e0d0c4954ec9af063b241a3859a9d9350dc48e838712463b247a092eb1ebe3d5471a891f240618648d35203926a480c4e193c49c6b24744908143036a49949f2974d1c69466e79e854b0a8e153440b919b255a50ec76b8f6b1246248448e83451dc624b498b8f71071e38dc49a89031bc60d041f19193068e0d0c2cd892b20d63d0495c8f572bd23b6448f95e11f0e476c75a907a9db324acaf485391db1378e48e838f21ae0aac71c892b24ca247c29c907328f23d1c2cd94951bc538de8cd8f6b123a4c5c1c78ee3125a3b5c4908345255a248ca1d88211252205c79e854b0a8e153490981bb079244ac831892b068e0d0486b8e391c6238dc2cd92651e824bac95c8f571eaa247cb8b97bb23ae14e40a5902d0e36437cbd08e7f2ede3e7c8e7890323c14c5e7718d3d125a466c9568c311dae2fe47b58bb725fa3cf440b94c3124224741a28b631f462f1c8829307103a248c6d7943b104232144948b350a96151c909931703760f24a9e92170a7241ccb168b5922122f0c988910d295e500c8db834322720d1c4958cb51b3a166caf4961925d63d5cb8b93e323ae052c0a1871b2f422f3cbb7948d21e6529c63d910b15563254bef942718ee448c6488b29262a2cfc80b51b7a8763b5c95689231ed6247449083452a7a14f41e481bb12520d1c1a0859b25d65c5c9f191b7029639547ac90df2f420e8cbd657bba0ce08e449594792f76166aa9ec921123e050cb8b92eb068e166a98bcee3125a466c76b89211ed624749568923102e153449a8341262e247ca9e8143036a57847e090d9075e40ac8458916a62f24d440b919b1ed6247498b8ee3125a240c76b8921068a50ec2a585470a7241cc43d8f4723fa0f8c1a3834323265ce42cd892b29fa1a247ab95e92edd47f649a887b20560e1c8458916a62f435c771892d23363b5c4908f6b068a50ec1f09317123e3e1ca0a8914a62f24b440b8f3d0a96151c29c90731e8e0d1c1a1859b20d6378e7ab8f551db1436648e891f2a7a050c93290d91f56) (ReplayFast.packedGroup 6 0x5e2c6d7974328923bac77790a31dce06d448b8ebd26ca0d14a828f1d0b36458c9f28e8d07925754aab93891b3a367c95b90851f5224529c4cff5126a06d4b8195ef281a52b4be48ddd123635fcb7b88131f0e4adc815893327123a42bc5cdaf2e865e0c49194492f16248448b918f2aaa4fd48158915123a4adc9608143071a24ccb819295280659a448d83470b365fec40b949130795fee48d8d9d1266555cb8b89351fea5244ac697fb28195e2e7738eeb1dde3af28c7d55527ea3e1c48a574386865d0a748c81d120240ac1c68e91231e5e2ca7b8fcd1cee3d72843c92d121a421a910d221123945ce49a81c322e55d0eba1978312455d0eba19709124206d47738eeb2a0a5c44aca89331c0e24740a1916307b6246cba1970912423e1ca0a89149c0f3bac777933327ea245aacad7432e225c24bc18921036a4e0cb8190e9256e3dac8b591c8a56f24741c38f86a1d35e0cb848921036a4e0cb81891b21d23bac77790a31dce541495b89152b2a24740a183871d1a4f94b1290411c0e51d4a0a8fab1dd63bbc851891521f2147478c9449230e50dc17689172756106cb89871b0dfe4d749b1859b1d261594a7c57119dd65d0cb848ee72a0a4adc49081b528925c44496891729a63daca43891d02863a349f2891b220a24ccbc096251f0e5324703912d28ea49f2882d7432e122484bc192c112365c0c48b9105122a1474afe841b26df466c9b75105925a3bac77790a32e865c247739505256e2484bc1971129a63dac48e92c11236521c0da9195125208fc6188bf9176e4bf48b8942722462cd4806980f178e441498381372e06050c9f28e8d1536037c06b8d3f1e3a512465a94512f823dd47c38341071e42d4af68b29266255a482d8b5b2f6e503c5e1934726222efc8869313295e442c98497df2f1a606c992942d169a575c82385870b1e04849118321210a4844b2a90c6a9a724840da8a9b122e5e0c61894491dd63bbc8518f751de2534c7d593f5122a499448e8bb7071e0e1c1c68143258257b4b349753252a5c0cad0966f211660f295bc921036a4adaba1d4491dd63bbc8519743123a3dac9b45569966a2cfaba1d4491dd63bbc8518e812e864d92740cee71dd63bbc0a18ebd12415d0e7738eeb1dde3af4ba197831f5659a46188d3d28925c4465a94511dd63bbc8519171284e448c77397c117f24da47b58bb725fa2cd4806980f178e44149838e810b1e21244208b4d2ad22d645949109167e2f0c5aa9311268e44345df94af26264c2488597df2f1a606ca1693249d035e0c491892128923bac77790a326d23dac9328387126606d48d4838d068a5d4c773859b307a5ff448b583d924206d449a97170792381cc1e9142ae875e0cba18bb7123a5124b888eeb1dde428c7ba89231862245c54d92a7124206d40a1958125825c0c9b283451f5659d4aaa9669071e0e1c1c689152bda24ccad0891b211624d4b8b83c922c63a0442490850b364e048a1968b29460e94725984a9d035124aab83470b35422e4999703123646f46428929166a555448a96752056037c06b8bf91dde3b9cbe091711eea5244909880f102e53bca618137292e34fc84582ed20ca21ec7d3916f1f9a393c7408f591eba57247465491a6da12bc84a52a79dd63bbc7738ebcae8751247758eef21463dac9b455b9870e24cab88c34516c552ce2e294b32e2157de9fa891b1dae0d1cb6483452bee465ab25d4c9122e3b5ca2494df2c9a3eaca9b922d2c963bac4418f370a8a56e27d2c9170eee532476b944929be59348d3854f1f4939ce49989171dae5934a9b922d2c963bacbc988831e6e51849bc8551068a39cab26cf892ee94a76bc19382ad034c6c6a18d7f2a82405465290ef2d01532e490891f29964a7448f9703068624ac9c196c9251e537cb2683c32e8641943b88769254e3af2ba1d34f234e3eacb3a85492e865af2a6fced709361234bba95371d79532e4908ed727923cb4b26947d1252532c93d55efabde0e1c48b93f529be3dac48d949120a5537e48d851b1ed6472448d903329be57bc49a94c52d1a146c7b597832e064e0c8578917251e17b4778919722363c4cb2989290a9252fc195922b12565294bac568d923640ccb46851b1ed6490aa6fcf6b123e246c28d905324875e0c9215193a3260f8a829d0332d1957be48b89331ed65e0c81993f51236146cb46860b2486247c2e48f6b068624ac7c49756a4874b04b8191c8a3735cec9b756a9967e2d6a88acf13232d5a3649092f7122e4fd41a2851b0c165b248cb8641068e56a2788cf112d1a40ac99b8916ad1b0d0c49583451ed653141a395a92d1a248488a8641122e4fd48a451159e223dac28d928527ea245ab46c34312560d147b594c5068e56a4b4691150c925aa288acf6b0a363c4488a928527ea245a88ad1151fe650dc8dc8935212a490cb218341126621ac1a294c51ed60d1cad4955710da0d0c28d91c90b6216d478895ef0bd6414c13d91951251438685190e0a0a724ac778905329be438c9f254df926a537c96481b5123e436c48b96d70a7214ec7a0906b2b8a4f12921c341298a0d147b583472b523fcc499886b2aae21b488a90d705c60f7c7189243036a247cb0485c5233d58267b58f110a364a149fa8916a33f57bc2f5919ead1b4454a628347068a3dac1e481bb07c60b8c9214f11868a))) (q (ReplayFast.packedGroup 6 0x54dc9169383251e463c0a694851eea410c6ff5761923651f445a9169123a0e1ca5f95552ce624549b691bd2ec224a4b13823f1c9253c449054bfa8fa22dca5f950ca8fb45a448e8387123651f4b3992d112423b5c8e492d122d22474bc18923070e51f47d592a312365c0c85094cb063e5e82850d169123a5e0c4919383251e4b444908ed7070e51f4b3a93412a6e246cbc58179028e5a7c7b987692dd2469c85092bd23255ba6b74976112520cac1e152d1a8fa555448a9169123a0e1cb3a92d1123659cc0a691a922d22474bc183872d925cd48218dff27065c0c1a38594a35345a448e978312460e1cb9a90431bfe46a48888929047e3922a3ec91b22d22474bc1892328fa5434a5f91951fde5e4c45388b90ee224a4b13929912423c0c72489151f52106cb56851d2e0646a48c0969926c60d0c83c913d251e3b34758892b126a3d6cb7b91412111392648e838712520cac1e194411f4e052c73f97a09e0724a4b13929912420e1ca3e832b0786570cba78f0326e6106c72483412e6a2454b4995f8a5333b5c94c550d923651f48b4891d2f06248c1c3950d2ac64dd47d4928f122a51046ff89211dae520490781452ef137fe8b4891d2882052c1c38dff2f423f149625441923a0e1ca2096249bff5cd448e8dff2d264102a5fd47d22d22474bc18923070e5bd4a66935f232a2454a5f8929125608fc19593cb0786452c7268e7f03e244e476b89212e6a553289cc91d2e9e5d9c89c93732f42395cacf5169a2d2246aa30d78b123d45a68b494611162245c9fa930312464d3c7b5974f115621b4435902b1fe63f1c49495b72e0616dcbe390790656589c1a083c3232e3f6483f89351d120f8aadbc51b1ed647228b4d4612606248c0f18f6b068e5b248b45461922e5184af7933712355186bc18922a023245c93d935ea223444448b54f3a86e53cc808902b12363c4448e9783070e248cac1891f28c256dcb81813927d2248474b8343125556debc19376a023404448e8f1112354046a79978320224fa449054f1868a0d1caf25011af06248ca79891b1dae404449995832bde4fa4a789131241e5de61a28ed72992147cbbc95292f565b2484e95b71e9256a2808d78329e6248c48d94372ec24ddcab1901123724b1a808c91b2ce64d7aa79d437122e246c78894f320220f141e3977112660a0413b827d12525ac499f8914ad632474b49959f2d6243b2bb8c91b1e222474bc19011079224841e382e329e65a1448b82ed286e587c48a9771123e520cb6480f7068645fcb26892aaee350dc48d961f122a3c4448e96832e065b6c49482752ee25732b6dc91b122e46f4b399194a9035b241a397a1239256a47bc9480a9070d14b429783122e5b241a383432f4256a44958f790ace15bc95397752c9a520c8388f371dca220c8bf85492db5404617183e329e7246c788891d2f06248c16f943720560e1ca7983452022247c0e1968307b65c0c499834306da24ac9ca8e972c3a4252a79c91b1e2250dcb0f891505be404448f94f3068624aaa79c91d2f06248c49081432e2e0f240e194f32d060e341c3902b1096070c19e836d272a100484a83a51eba450cad096451f56153c9af501192363c4448e978312460e1c49994372c3e36741c7838d2056035c06f8c31176e2cd41768d3f05be43bc54d891721e2486c80892171ffe24a4642962d224609d4b138b292d662cfc9988b5b20b6602ca078bc720362f0c9888e7312422fe40dd913d07924fbca7a910d2e0604dc92c8b63177e52bc81790a726f24c4c6bf88172216411cbef9429292e54bcbda92752cfa4c94c0d940b18f232bc1a1892b196a212cb068daf067a5f34a06836d11be3e7479c84012c32499c7c592f5265250ac98c8bcf2b0e440a739d627205624741c394611dae0d1473997832d063f3c1a1892a9ce724741c39627205639cc1a1892a9ce724ccb258e72a1cf439c4915367a7ea4d9a8add15b2eeb4a9c76b969f28925dd2874d02b24e54ccebca90149c1b38340cb5115a22a3bc2b6cd6d9008a24a2775d3f526c94ad695a9228ac8b5c0cbc189232c8a50ec2cd5199a9863ddcaeb5069925a1ddc8344fa9923614747d4841b23314d969e1943b26c95e2ebc58343125541a6496890320d15e2ebc5978312455e2ea24978b1dd63bbc8518ee7266624748749709036a050c75e908726ca54148b183c9126a5ff448b5087a10e3eacba15087af1643a48438916ae873bbcbc59333123a5c240a18daf20820e1c6ce8ee721d25d0cbe697fd122d5c267758eef1dce3af449050e9a6662474a248eeb1dde428c499838721d22484b848e8129a943a6999891d12660e1cbc5892d1f0e499448a8fab21d2541a999cf6b1dd63bbc48b93f52ead5756bc181b527055e2eba18eeb1dde428c77394492f06248c6d7978b2e1224840da95d51de24d9499995051e3a24740a191631d1a0f242c992c11fea24d4490891d028653240da89172e0646cc1c783872e5624cc6ce940d1236144c28f9195288e3774be48e911afd57567758eef2f165754999891cabab5e0c7758eef21465124bc597091242050c96083472e0651247758eef21465e2cbc189232e1224841a2859b1dce4d94a8295ef036a245caea8f77071a46cc7c38e6f122a44b49f2892925d63cb4b0e8fa8ae135c2476b93acabab5c0cbc189232bde) (q (ReplayFast.packedGroup 6 0x55748589306a7ff55749ff93069fff3ffc8915427a84e448a985d55d2615513eaae944eaf675574bd94fddaaba3f7291ad02b21ba43b2b8fd16920565c7a9fed3fd122d40ce25693be9d6f3c44494891b0a3643744998eb72066245cb7d93f5246a10944968ff31d164dac48b93f51f065c2c30794609e23246c86e89331ed640ac195891727924fd4788892d0686604a75bc91b1d6e43748158f7d27924374499832b125258ec7b583431256446c8a44f7dac763dac86e89331fe624b4bb3834312553adeb1d93651d6e40cc48d92359ed6146c91a50dd9ed643744968f7d298a4d9c48b50dda1ba3dac81596c926d224d4bb58f7d26ce245a9b4c3c926d20f8abb5d78312365dacb8195f712525a549bb55f7847e5e0c86e8343125657dc1a296c912363c44bb585b50a3616c47b5886d10d640cc48b93f51dea43a4ba79285222a465c77893732a463adc85183470682516c20b876910f23e242cb934f2aae3a74767849312723f942f09419283e1a3c2be8f052e5d4376490834520663dac48d851b122e4fd4c0a9284abef40cc7b5891b0a36245c9fa95f725095a56b4a9430a9db5574a76576baed63dac8e453699ed6245c9fa974eaed7146c48d553fa2d254fab36c14312420d1476b891b2cda498c1a394c52ed64da2b36d4312cda246c94581c3251e240c0a189211dae4d0486e93bb2a364a5ca9b8916a52f24841a2856f0ace41c494b951712063b5cb1085910b06245c8b4918d10d25b7ab36c14312423b5c7d59767068624aab47c0ff2d1d5aa66ce91691b3d413e86b82a5209d57ee8b495fa9fb705340408fdaaea7470c8e3814d2ea552be152823726e55d36a188921028606d4ba6510fa8622edcaf78bb4a9c324cc1cb95f2aabb5e0c6185431af06248ac08d78b3022245ac0ac347298a60542cb4f7dabd20d0c495510da5fa4ffcb16980f178e43d48868f7d261255fc639983b191a37746558d771aea511c812943110b255747bf94e1221d4c2e98594aea623586c827500da01a603c5e390f526222f445e1921722122ca4b545169a2d224b4b3689032cca4dec48d5665acca3bac8b4892d2cda240c8349841122d41a68b4966d20d2245ab32d169125a57a41a1892a9dd745a44968eeb2bd25992775ceeb2c26245448e9441274a050c49094c52c414e968b4892d2cda240c48b8777274a0d149b28eeb2c26245448d934f20fe1ee49a88edf25aa2474a209341068e247c43d88c51df248549da980923763a7c1a193a0a42b245c21185490a8a14d490a913b1d3a166ab09d169125a587c48d551b9242546c86e4eeba2d224b47b59767068624aab36d66d22d224b4af48343125559b68b4892d2cda1ddc48b566dacda247448d8f6b22d2245c99b8eeb26ce4fd4455886d2c2559b648d966d1f2e22d41c3893522d252cc6f99679124137ce6f98923126a0f240dd814b20bd52ce8b4892d2c3e245448b94412cea3dac28d9273296624827cbc8b51be6248c1c38935123e070cb41839712365c0c7cb959d2db624a2aced703126a247c1cb8df31246070c1c39169125a0cacace83c32c3e24541a0959b288245acb67566d926a59b41be891b103a37ccae996831242247c76b916927f559b649a891b1be645a4b3695d32d06248448f8ed726f64feab36cdf3124659b449a83872b8645a449681db068624aca2483472f42425c9518fab2ece5884b42892107be052cbf591beab87570cbd18df322d224b448d9561120624d4b2d91272b0624849fd891eaac3558448d95c325ee5e8c6f9892322d224b4a5f89212e96560489381e326ea383c8e097452dba4f0c815967323915d168b497a31be6248cae194bf12424dd4964892d118a1ddc48b51c1a2d25e8c6f989232b8652fc4909375259224b48e088c50eee245a8e0d7a31be6248c97b95c32ac252fc490974b2b024dd494792c9070e45a489381e31c1e24d449691c124c65d149b294eb1dfa41eaba2d16911624704ba2948b12554706bd18df312464bdcae19561297e2484ba5958126ea4a3c964891b123e0e1c8e0943b22d2449c49a892d24164aec3d487af290e3d1c4348f5b29d660127a3cf4720e5521e28f9673290d383e48d891f25924a3c49a892d1c1e3abcb4b88c520565b74952920b257654843d788691dfa43aca1d91c1290f41cc7a3854525a943ae49696dd298a43aa952c91b123e24b4462902b068e0d0ca62892b254a521ca4593510f721c9cc028ef910d24e84b3f91c1a3824e02952d4c5254a4724ad48f552f5552fe48d97a322d224b41c394bf2ac61514b3992d4aac7246cab18ed7239152febd183871236558c76b95c322d224b448d93812ce65b74a628ef0aac35e8c6f99560ac3f245c3bb961eab8745a445a937b12354bde8b492f7116a4dec48d52f7af4637cc491903322d224b497b912726ea24d49648903118a0e1cae18916a5ef248448b9169125a4bdcb6e94c526cd5e8e48e97a327ea245abd1c91d22d224b47b597672f4545a68b48916aec35e0c49190d705420a6c9b296211eb2248405483c9037605348b1547da1ae4d928b4d169123a5e0c491838728fa22d445b97612e064ddc9c1928f123652fcb7a9675122a4d048c789212d920d0c49592a729be44a40bc96e8a9bf469ca6f915b123e0a0419581790785463e8b4891d2f06248c1c396752682) (ReplayFast.packedGroup 6 0x2f3c71c9773166a247c90b962d1536245c90d8fff16522cfc5ad97b7178643cc5fc8fdd125a0d145b18b55268e2efc9959325303631e4c07900b178e43d4858930b26125ed49968903126a06eca3d891d071a0e3c81583c91b5e2434be689bf2bd234f49bc90652c6a5814ad88e27219a5a9ca9b9364a6935aa4a18891b125a587c48a89172692575448f921b15360d1c09b813b2e0638e41a28903126a06eca3d891d071a0e3cbb9902b079236bc48697cd137e485c5e794492c8a46e4af291bd082e4f1c9c093790a7a419492c962f239e497cb028e251c023cf48a1814b28b14f1eaae94492e0657945fc964516c634f44968b351236421440792df208e52549e395b0a8f751ecb7d4e39a86224b44818935037651241a38e39212e4a7271cd431123624b4481893506820f240dd8e391f56587c8958915257e5d92895d4311f5624b4481893503760d041e483e3225626fcaf4891b122e587c9169537122a4afc92f90df2f4239fc73a93951ca2429484d93ab20ce3e9c71890fd282645a271cd431123624b44818935037624741a083c907c657a4a24962126ca38e4b0f919525aa2454b6c92bf24be437cbb297a11cfe4e54728952b1c62552aa95d431126a0f240dd98512a5538e6b5494312aba24b448189350792246c1f18e39176e24741a081bb1b5e2434be6834516c657a469e95d5123e485c5e79449166a58845fc89171536587c8ca921b122a0204abb95b12bae3f7cc258e512d255756bc195d5123a4b04b8195812b7246cc7c39265025224547d59339126a532448d8fa112524d8cc168f2ca6c750c4a248915122e106c9b18e2d2e263e8449495f3260e5e2c49695e92a0e43e4b108eb51d3260b4ae08f5b2792447c89997e726ba38d437f84932ed146e648d91b926d93e867d08914a6734ce4a70912b125a0d1ca8e8928ab035e0cb5494312baa2474ac092c11bda5c0c0a1891b1e22035c48b8fa9122a3e1c1c68e8b2cd246f49b796d92ab642fc99790ad2f264b8c84283451b5e50347fa97172aae38361a39644af275e0cb5494312baa247496095811bda3c4406b891b122e5c0c7d489151f0e0e347459669237a4dbcb6c90bf2ab64cbc856838f02865e2cbc987711eb63db46d7940d1fea470cb8b81251c1a4a1a997c929205635d4ac690852c4608fc1b8932f224542fe494902b169a2d2c82395d70242046c842962324464cbcb0d90beaab7512476b83452eea556c3b4880f25c542b6bc194312cd23a2caea891d25825c0c0da89171f5224547c3838d2056246c0a19449215a211c40e8901231254fc83296cf1cce39acac492b50b3542b6a18978317f2575448e92c12e0606d478889171f52245448d966926de5b648de8c8512523a2c7c3838f20562a6cac080d71bda050c5db823f215a54dc3b894a5267a4d94b8f92e32c36598472082df05da5acca958d2d1a7e0f3cc089056a15b50c448b8a9b036a5e2c8568e5d2a72415c69f877712065a3c853906510f245bcb4f9726acd35e0cb5494311d16575448e92c12e0606d478889171f5224547c3838d071e40ac48d8a9b2b02035c6f68143176e5e2c59a94c92cd25dfc289851f232a547ca23957b208e36bc4948c8523163fd4a068f4d265e4b8cbc987710eee5dd485695391a7e2fe482b8901231254fc11f837f20ca21dc7d3916f20a2393c7bd92211d225d3282bd4312aba2cd448d8d7f027204dc6ee8b63292d4b8e8159379138e4b8a7a6d55d232a2a6c48b978b068a2074407854f16c635fc74b935f1e6e37745fc8f4ca3175e0c78895d5123a246c0a19669232a24a4bbf94c91d164b04b8189171f5224547c3838f205653ccba9823f250e0e9c8c590570a9e4b54bcb5287af0650c40da83c925820db4200518ba9e60e9c8c5905712065e5a745d783286224d4aea92c12e063c4448b8fa9122a04e47458e0d286224d41e4891d1f0e0e3c0da9287239e398c8b9959e9c1b5e0ca1895d5123a4b04b8189171f5224547c3838d028651241d283470b3657948a197169d175e0ca1889350792575448e92c12e0606d478889171f5224547c3838f29925d4c1b693949e235e0caea891d25825c0c0a19449123624b4af489170eee3ea448a8f87071e0e3478889031d1659a4b1093651c1a4d3a745d4312f0624b448d95d5123a245c3bb92c12e063ea448a8f871e22240c49a838d2056050c0da8e8b27024de483286252ac93a2ea1881392e06246c842880f283a5c5caab83472c893c469bd92e29c1b50c40da893507925c5ca9580932eca0e9c706536f92364dbc9b655d5a862246c28d8f6b28925754b818347025a165299cd4f326715bee48d8917123a4cdcb7d8f1112515da6bb4859a9fe71da444193789d0724d41e4814b029a470cc2593951d063d72891d61b22954ad68a192b4a3f347e449a568f90f6429a8bad1750eee245a8fcceaf23f13fb649a90d724c6554c7f69372ab3f2474b49959f2d1e3d72baad35f2ce64db28b4d1692ea946268b49188a77b45a49de5175a2d245d29bcd16926f1429e8b490a6a60f0e7c49957af872624ca840c395126558ce13f8932aec30c944994e91a2d23a42965d2cb122d60561a29814a0af415cbb0554daa9a2472a57d4af12594ac695889329e6f3cdcb194df59bea4202849d093122d4d262119348a5e34bc4b5497aea163)))) (q (q (ReplayFast.packedGroup 6 0x4748fd8ff524ea6114639940d28563234949550bad52246caea8bcf166a247c90b8a9b122e486c6d78d3f07923fd4a068ee7068632d286bd4312d5252846d78901120634fc48e8e3901be035c774891b2baa2f3c59a891f242e2fe454d891724363eacaaa95372f82435c7fa940d2a1640ac7f9969f1dce0d0c65a550ba862557448a94a11b5e24046bf89031a7e38e406b80df1236575448f891724362a6c8879217179e2cd41a192bf196a3b9c79b84252db224a46428341047e4df41e68f5d06420e04a85835b1cf63fdc7d397b904f654e29bec929047e0f8cbd082e306424f2c73d8380a1af50c471c891d122e555448a8fab29422404aea891f10f606ec1e488df11ba233c86b937d2056418c95f82e505b60d0419e8f5d21be5ae473a8380a6fb246c48f8ff326f25a7c25784ab2066491c29c85352682458c9be93a31ece1ba4b1596e70b6a4dba777d7832ba624d286bd0d72146418c8158ff29dd350c45fc95d51c72247c48b8ee91dde3db4916975927fa24d40dd83c92896470c9ca8777286e48b47b68fef0682437cbcb93b121ae40fc9b253fdad5238e448b922d1b5e3bbcaea891f1dd25d643bb94371eda52847f793fd281a3fd446f944b2f2e3abca3e53fd923638e448b95d5123e3bbc79b841b245a4654a50890106823ba4bac8fef1afe2f3c8878b35242e58b454d921b1ffe2ca459f8b5b2f6e2f0c8798eed28c64cc482d940f29ea2efc99587771a7e105c211889f115250dc24692fd301e2f1c87a90b1289e4c249fe88db11ae1a1c3448d2f1aee52ac6ee94ed068632d29fed55d2d5224046bf8bcf221e2cd448d891f242e58b4c078bc721ea513c7ff8b29167e2d6cbdb8bc321e63f74bda8ee91dda518c998905b281e53d45df932b264a606ca058caf18f224a49fe8d3f1b5e321497e90b126124cb4a7f92471d5e151475c93651f1e435c97c937324ea50ac9949541195640947c896232c361be438290cf193e32d471097952f72593c80a5377af064dda773d6a92aba35fc88792fd2c5a603c5e390f52162513c9848fff16522cfc5ad97b7178643cc7ee97b5265a3bbc773917128a25f049988cad20b65834a0794f5177e4cac99294ed30363774a058c791aee35d4654885906ba5e548cc97bf2d014efe48b891f1e6e607c9df94ff2dae49ecbab581fa89251e42a485450b294376a188e3912363dac28d90dd2bde607c48b5401aaba31dc6488c73191a32ac97e93ff28022cd448d900d24ea513ca1597b530764ca46578f7f21953bce48e90dd266d52861a29783270650c448d95d51c72528448b928f03764b249de9189286e1ddc3b4877d1de6437449491f9123a3cac2db96ad122a498c9b28935095e5a7c79a9088a4c740ac49a90d724c6554c1bd97e3213d3caeaae94312d52246caea891f294238e448b928f25924ef4819853b179e443c59a92172c5a2d8cc078bc721ea2a6c90d8fff16522cfc5ad97b7178643cc98591891de61da4a31933120b6503ca7a8bbf26565eccbda95cf3036502c6578c7925fa42c4984932d21ba24740dd91f90efa24a43bb8d3f205650dc7fa8935047e3cac1a3963920e64a34b7b8daf2e6a5034a2b8f7721123fb4b4f9364a8af35fc48e89291aea0e041a0833d06423d7495f94572d2540ce81996989eef50c40dd893512363ddc7978ecf22813dde86e891d2056246c7bb96f71f62052c07b91beac732d8c8878bcf169a58e4aae96a9169a35fc657932d12522d8c48f891724362a6c90b8bcf289256a476b8daf06862fe4a068cb526525834aa08cab2f2a60dc6ee8d771aea217442c90510b3616d4946968128a251549df85491e6d4a3672e97c105424a34aa996f6b06f55746428929221e50fcc1b82a12f82554c9764f2ba8625574b548d7f037624d45b18e39221e246caea8bcf28922cd47958f231e4e2104b0c9447298632a4a14902524ea50acc2a95a91dae36bc1a18bf9196a4ca49995855b0aa50c2a50d431294206ec94e54a1a862246caea8bcf1c72443c1a28b63102e203ca618b35123e485c54d891724363ffc5948b3f16aa4d1c5df932b25fa58b4c078bc721ea42c45ac9109178643cc9859309103a484c1a18cb5068253bc1a383812336512449a8ff510f65634a5090a71a7e4a7494793bf241239f484494e909222fe48499135a892153c2a8913525be166a761cec31d824efa89ad6a9103a35fc40794490a9e154421184170b3652ac6d79135281a1f1c6ee8d2d29d9429ebc1891b102e20741a094ef24260e0449a94a1123e21ec48b8347101e0d143bb90a724164904173964323b2480c3d487b51bea60242a785512929482ea18891f126a21ec3bb90a7251e482c9df8e7d2112590c8f187cd1df2413a71cc3411c7224b4aea891f2df621ec9bd93bd0eee245a9bdc91b1c724deab7dc92d2df64f8c71c892d2baa247c8ba90dd286224b449a81bb0792246c8ba89172c3e40ac3bb891529164ef4832925924be0b2c1669693257d4f8e71c937b123538e6a18892d120624d40dd8e39253948a6a188935079206ec91493e320c2052c72c984b2f4138e6b54955d1c72246caea891f125a0d14481893528f624741c6838f2ee636bc48697cd16c634f490b8bcf166a245c54d921b2692147c7d2904717f258d4410854f2b62424cb535635ad5250c4aae891b2baa) (q (ReplayFast.packedGroup 6 0x5b649f490ef21ae59f485f92f128523e2c93a942b2652550465590252dc23dfc98f8c6b18d207f47fb55b1a5fa4ffc984962d1ffe2ca459f8b5b2f6e2f0c8798fdd2816321449495b1233a60eaa9fc9170ed24374b81891b2baa247c7ed91b92eea0e348158e391f5224548de892924325b64423881d270214f4a9f893526fa4fa47c490d7025a59147419717926a0f249be971722c6385c6f091433096488c8e182c31bed54fe40e89012a7d51c63bb89032d1d4ef63bb890327793f6ea648e392bde4374b8189171f5224547ed891b0a3e144caea891f28d22d8ca3891892426208440794ef20e2153c4948e9729863decb0c921906822fe4a8f935f1e6e3eac7ba95a11eb23d7413a97e89f4f3774a06551f979e443c59a891b123e485cb16891724362a6c7ff8b29167e2d6cbdb8bc321e640349858fdd2f6a32b45aa9347177e4cac992981b281632a48128c7925fa42c4984932d2a3e208449494ef103a484ca1b87770ee23e9c69f95392ef64cc482d942924ea50ac9949541194a408c69f951f1e6e3dd47ac8daf1c8e5aa4a578cb4a8e357bc832887b28e224d4ba991c7071e43b28c4d0dd2e06245c7d48915123657548c4902b2fc24b2c9de9235276a1514baa5235a99238e4af790dd2e06245c7d489151fb648d4045891b20565cd47ac8f731b5e547c8df814b22fe5f84a348b632baa247c90d8a9b221e2f3ca24964b2cae44445fc96150b0e0d045a694ad30a2237c48189011fea34fc6bf940d2ef63772965d4c91c7257bc8c4902b237e052c86e9703122e3ea448a923501165f847ed891b0a3e57541a092cb0efa24a47f787710ed250dc48d891f289240cc9238ff128f212348f18f7b21463dd437483431eba3d6490883212071462648d95d5179e38e4887891f122e486c54d8fff166a4374a348b63201a485cb168b29167e2d6cbdb8bc321e64c2ca6495ef2e063ea448a8fdb0a3e46249bc8ff3286e1ddc3be87711fde518c494933124320d0482d9047285254bc93a97b32b9e50acbda981b281632bca949341280636bca0890330a8a183c8c05411a08e547c69f910f251e18ec5fc977b26525504655902528223d6414d83cf280d504664289291a7e559ca088f7f2046582c98d8ffb1a863504b5588df2ffe50349195529923657545e78e39221e2cd448f92172c5a245c90d8a9b1ffe2ca459f8b5b2f6e2f0c87990dd28d22d8c806930b0ee2518c998851f208e54bcbd997b520b6573cc0d940b195e4bf48589309265a503ca7a8bbf2a3e1df44948fef286e5c0c7d489152a525a64b2b93b31f565a7c83995a11eea3dec7ae8f5906425fa2b4cc4ad0c325a62a94c91b123e485c90d877128c64cc482d877d190a24a43bb8d3f16c6147c5e79449166a40cc92395291fe251e4255848d23c63a5cb3190a31eea1ba45fc85871b5e4d947ac977b1e3e559c9cf886122a25f34a0688d91fe943761a2891b2baa437476b929d251e4b2495393bea1bb38e486e891d12364ddc41089292baa247ca5088b3204e245490c881d067a0d044078817298653bc909834707020d0c5e7910f166a485cb168a9b122e486c7ff8b29167e2d6cbdb8bc321e62fe45b194491b5e603c49a92292f9a5e0ca7990f1203a0d7c08e8f8921ae3e9cbbd8e231a7e5984af487d32621603e65a8bcf221e2cd448d891f242e58b45b1980f178e43d4a278fdd2f6a2a6c48b921b1ffe2ca459f8b55268e2efc99593253036502c657960d18f222cc81394ef068e22748cd881725fa42c498489032b1a34fc7b78d2f21e239747618ff5226a424a7b7cb351236485c7ff8b29167e2d549a38bbf26564c94c0d8821125220746bf977b1bba50349788ff51f1640747b7958720e243dcb9e56a9ad525a02a38d47128615e0ebc190e6aba75e0cae955efabde50c2964d2c928615576aae9020a92f5574a4b50f7aaba43dabbdd55d2ef56146c289430ad075e0cb4156abad525aaaa1fd55d287d56c6aae95b0af9b5aa4be6581baaba606a926d55d249960c6c189430a2a355748a85717ae2e50c2947d28f28614c7eaae931ea81b5aa4a065329aaba4ca29f4d78327d14df60dd9430a99b04eca1856f5826e50c2a34c13928613e2606f9430a1af035ca184eef837e50c2774c1c128614e0ebc19382a4330a841c79218a6ef50c4b54955d1236575448f8e3921ba247448b921b15362fe45b194a1221e485c5e78b3526ee037c06b8ee91dde240c4808d3f1afe36bc86b91951f1224a4851823f26ca51a481588a906865bd49a794cd196a245424e834126fa0f247fa940d1dce3d6c7b88869208e56346ee977b1a5a547c16f814d0102481405493e7257e5e84011832122954df6a18891d2942240471c891b11525bd448a902b26fa052c07b91bea8d35574b548ee9123638e4aea891f1f12428c9b294a112024654494823f190a36bc6bf89031a7e21ec5e7910f166a485cb16980f178e43d45fc944f1536245c90d8fff16522cfc5ad97b7178643cc7ee97b525fa42c498493790ee251a4be094632a0a51449988cad20b6503ca7a8bbf26564c94c0d940b19524094a858e652f423984733948d295a4074c1d94fa9ccb50c4b54955d17f22f3c59a891b123e485c54d891724363ffc5948b3f2662416ca0794f5177e4cac992981b1cca39a40a593b12bae4e4c0db81bb2852) (ReplayFast.packedGroup 6 0x5dd49a0928f02f624d424d9675111245247788631303e594a953d02b068a3b5c1a394492b5215bc9538f6b25164724b8193832eea4a3c7768ee509364d04b659485248e5cecc0f90651e123c04af9976ca6833dac9a0967530294a2e28d905125165f94a1b94bb2ee95cfe95394491dae5cfc8df817f2c9a5ea4af157e58a765324bf291bf2d7a592c96d56bdad7a126cbba502baba624827b5cf6b123640ac99b95b91d2e1da41a1977512553daeae989209d2f3a5cae989209d2f246c81593372b723a5c7b593789d2f0d1476b8347102e203c84e94c52b513dae48d902b266e0d147b58e972eea0d0c4954e97ab7221fc74b834312553dae48d902b266e56e47b59703253a4a3c1a1892b254e5dd4a7188792d0624d27b5cf6b068624aa7b5cf6b2a6e5294a6296209ed72484ae9c3431256574c4948f6b1de638e4adc891b2baa247c48b842528ba5324b3991bf02964f24a1b935ea7934f24b8392132ec25b04b73545daba624a448d95d5123e245c21283471ed63bcc71c95b9289251748dc97c30b6a510ca1b97072f41510e48b891b084a510c8d3967b2022125c248834321c1517648d814b28ba41047d58fa0aba70d1cae98ff5126a246c7798e392b723dac5db92fd166a575448f92172c5a2f3cc16891715364f24b5f8f2d24363ffca1b96332d6624b459493312bd22cfc82d97512266409c5ad97b7281e53d43928345122a2f0c5df8b6321e64cac80695cf2f6642c4985981b2f6a4c24a05932d195e517473497a0a8bb052c07b91be9cd335fc734945d1b5e5032ae9cef31c7256e4ae996851dae57ccbd7908107924df4876917b27625e82876cef31c7256e4ae995f307923b5cbd7937d1ed643b4bf597a0aba73bcc71c95d32e063dacadc891b289249cc7d596732b2d3dae71c94491ed657bc4969367122d38e671c8916a6cf57a49b34e3992364cdc75b891c9de7246c48b8ef3123657545e78e39221e2cd448f92172c5a245c90d8a9b1ffe2ca459f8b5b2f6e2f0c87990dd2e063ea448a92fd1fb646e48de96d91252321490c983117f24ffc7ee92e32a7e2d8c8068daf2e6a4c2c98497b5265a4ef49c09213210a207440794ef298635fc5aa94cd2dea0d041a19347196a2efc99593253036502c657960d25f624d47fa958d281a37747ac82752ace4f2c63981f9191a375c655905b2dfe50a47bf927528564ca27accfff16522cfc5aa9347177e4cac992981b2d663d64b2c931f21ee46ba97dd73526fa0f241a392fb220259129dece3921ba5c0c48b8fa9122a3f6c8de93bd126a4b8c8dc96d92e6a55329ded0dd1fb638e497197032e6a245c7d4891523725b648de93bd2a9b0f249be8929243257bc97d954ca77b246caea891f122e5cec43d93bd1a7e43747ed953f28f2591471c92e32e065cd46d78b6330622fe47d48915237a24a490c921b1536485c5e79449166a3fd4a068341068632d41be8d7f1dce3d6c9bc9539294a21a477c8fe3274154e648a892906822f3c8878b351236247c90b962d1ffe2ca459f8b5b2f6e2f0c879900d26163f7490c8c852bde54e472e933120b6503ca7a8bbf2656573cc0d95b11bba52b4ac392bf25f25a4cab394009eb72f3c88792fd27fe2cd448d891f242e58b490d8fff16522cfc5ad97b7178643cc806930b26123f74bda932d190a24a43b487711eb654e472e8f6d26623d6482d9567281e53d463b8bbf2656573cc0d92f328023774c2392f8aa7f04b486e52e3a5c60d145b152e3871a246caea891f21ba3f6cc188e392e06245c7d48915237a24a490c92e32a7e4e048428345101e48a49758e0cb0635c0c48d91b928923b5c1a2859530623a5cc0f96a2aa7f24d41e4937d2a7e0e348158e3921ba5c0c48b8fa9122a246caea891f1fb646f4494921923725b64b9d94790a7a4de48329259296e471c8e182c5024a0534b2291632e2e555c6fc8deb2c46586c9a652e3923657545e78e39221e4bf448f891724362a6c7ff8b35201a42c490b962d16522cfc5ad97b7178643cc98593092a7e0e3481590dd2e063ea448a8fdb237a24a490c8c8523725b64971971f2d1e51c4afd932f210a0d14407919b29de34fc6bf941d208e36bc5fc8b551fba4d1cbda8bbf26564c94c0d940b18f232bca1f94a52a6e4cf4b0d96611c8253ccb598ff5281a3774aae960d204a32d4ab88ca8a87f246caea8bcf1c72443c59a891f242e58b448b921b15363ffc5948b3f16b65edc5e190f3201a4c2c7ee97b516aa4d1c5df932b264a606ca058caf18f236bc43d90dd2e063ea448a8fdb237a24a490c91b92a723974a1f93311bba416c978940d28523e2c7fa927529e6237ca158fb329fe5b5c9948cb51eb65834b8d553f871a38e486e9703122e3ea448a891b2baa247c7ed91bd125248648dc96d9179e443c59a92172c5a486c54d8fff16522cfc5ad97b7178643cc3bb87690ee234fca9c8e5d2eea4cc46d78bf920b6503ca7a8bbf26564c94c0d953f1afe51a45b1900d261656c4be693e9265e3e9c7fa53e9aa7e245c86e97031236575448f8fdb237236bc59a8bcf242e38e48878a9b243646f47d48915125248641c687771a7e1dc472e87692eea2fe47ff8b29167e54e4998905b281e53d45df932b264a606ca348b632c5a2d6cbdb8bc321e6403498595b12f9a3f74a0597b5195e5bd4a668d7f190a))) (q (ReplayFast.packedGroup 3 0x42d4b388b5922125dd47768ee52f82608459497030b6e5a0c7fa8bf71afe3b5cbb3892d1a7e36bc887940d17862a6c87993311fba55a482d94b130365ed43b49195269e32147858b3518d650a4a0057b5ad423e8cabf9427216a59c45ac9109179243d4a27910f178643cc7ee97b5281632bcaf78eed1dca5f04c1097032d0624d42db8d7f13424ac47ae8145237e03dcb7b8fa1166a4274642919122195326a62834520563b5c1a392a7123e3dacad485950ade532428d9051237e3de40a297a0a54f4a9c1a1892aa54f40ac7b58347254e5124a64851b13425cfaa24d2a7068a51248158ed71ed64724b8193832d06) (q (ReplayFast.packedGroup 2 0x531419e83412ba64a74b41892b196a56a485a8bf71dde3ba449a8ff52eea59c459493ff1dda3b94c108b592f8244245e490f5289e4c24bb393f52aaa45fcb3a8bb71c122cd45e197a1295a2cfc87992b129623f74bfe87692cda606c7c48d3f153636bca068ddd249a525c9b8842519095d9eb50957f284e) (ReplayFast.packedGroup 1 0x122e246c815891d1d6e4cda815d02b2afe509c7b58347068a2d8c76b96a11f46402c953891f17a25324b8185b70b6a16c48988d7f0686)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010020010000000120022000000000001100010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010020010000000120022000000000001100010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010020010000000120022000000000001100010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 56, 60, 109, 113, 125, 128, 160, 173, 184, 252] 0x1000000000000000010020010000000120022000000000001100010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)

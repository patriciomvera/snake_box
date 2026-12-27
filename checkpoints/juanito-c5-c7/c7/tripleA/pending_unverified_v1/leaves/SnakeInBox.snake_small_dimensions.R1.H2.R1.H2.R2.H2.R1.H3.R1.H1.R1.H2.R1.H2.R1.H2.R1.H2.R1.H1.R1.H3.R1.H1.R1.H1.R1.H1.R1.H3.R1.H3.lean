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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23644c859)) (.fork (leaf 0x1e21c436851) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xd7da834e)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xbed7623a)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x60040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12b826)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b22644b895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12789e)) (leaf 0x3883906a0cc19031461044)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214424811) (leaf 0x121892)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf85e93d0)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 11 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 4 2 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(filled h 31 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc708df)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xdd5b324a)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc4d82302)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x10a20c02803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xba56d2d8)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762744d81b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1298a2)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c468871)) (.fork (leaf 0x19a27446885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd2d9e244)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22a453829) (leaf 0x153876))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12f82e)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d432855) (leaf 0x106605408))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023fc608bf)) (.fork (leaf 0x1622b45588d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a2644a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xdb5af24a)) (leaf 0x1822fc5e841)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x104147) (leaf 0xc1d7c23c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x7c078)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf15db3b4)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x400708de1b034050060)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x10613f) (leaf 0x11b886)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xe55c3250)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x114a27)) (.fork (leaf 0x15a2744688b) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x122894)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfe1dc1f837)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfb5ef25c)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 18 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 2 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 15 2 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c237c6d85f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb155b2b4)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b887) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b736c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b45686d)) (.fork (leaf 0x13224444885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd212414809)) (.fork (leaf 0x15a2a452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12d82a)) (leaf 0x1c234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbc571238)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023e4708c1)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0x12a8a4)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1a625c4a893) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd4da2342)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x19a31446885)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x15587a))) (.fork (.fork (leaf 0x108a0f) (leaf 0x130830)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 3 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1e43a855) (leaf 0x105603404))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62b45582b) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xc0d7a2f2)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf05d93b0)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2023846f8dd)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xb5d642c6)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x142854))) (.fork (.fork (leaf 0x10615f) (leaf 0xe35bf24e)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x15626c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xce595242)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x15229c14827)) (.fork (leaf 0x16e29c51887) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x12e82c)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x119802)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2023e474879)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xde5b524c)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1e23b4758cd)) (.fork (leaf 0x18e25c47887) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10c14b) (leaf 0xc758730c)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3a05406805)) (.fork (leaf 0x15a29451885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd219424829) (leaf 0xf55e3258)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ea394718c5)) (.fork (leaf 0x104a07) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xbb56f238)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x2023fc788c1)) (.fork (leaf 0x17626c4581b) (leaf 0x1458da))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xea5cd252)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd3da0246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ce38c33863)) (.fork (leaf 0x1d22c454889) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xfedf625e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 13 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 3 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c2374688cd)) (.fork (leaf 0x1622b45288d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x2023e47b879)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xdc5b124a)) (leaf 0x1822f458841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23a464869)) (.fork (leaf 0x3105209411822042804) (leaf 0x11d633270))) (.fork (.fork (leaf 0x19214424809) (leaf 0xc3d8023c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c62ac538a3) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12c8a8)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xb85692d0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a26c4981b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc216428821) (leaf 0xe6dc6250)) (leaf 0x1d232444849)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23bc68871)) (.fork (leaf 0x15a2744888d) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf21a42c849)) (.fork (leaf 0x15229c52829) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f125c)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1c237c6b85f)) (.fork (leaf 0x10a177) (leaf 0x10be10266))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb355f2bc)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1ae2644b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xe05b9370)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x19222442809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15e23c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf75e73cc)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11662526c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xbdd742e6)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x4e01c)) (.fork (leaf 0x13a2544681d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xed5d3254)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a625c49883) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd65a5348)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x1025fd260)) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1822f4588ad)) (.fork (leaf 0x1d62b45588b) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd8daa248)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x13783e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xbfd7823a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xefdd8256)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4d622c2)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe25bd24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623c4688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe218428811) (leaf 0xcd593242)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc21741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea3d2)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 4 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 18 2 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc788ef)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23d46c879)) (.fork (leaf 0x16e2644b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12681c)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x18e23c43883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc6585308)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x9211404805)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf4de2258)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1da3a4728e3)) (.fork (leaf 0x102a03) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11c888)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xe95cb252)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x15a2344280d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x123816)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b634c2d853)) (.fork (leaf 0x15229444829) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xfddf425e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 6 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c2364688c9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2644a885) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23c474869)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac528a3) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf1ddc3b6)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb7d68236)) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xe5dc4386)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23bc74871)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649490))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x19231c24847)) (.fork (leaf 0x1131a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x106a0b) (leaf 0x133836))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xb255d2b8)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb836e)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x19226444885) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2b452885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d21c434829) (leaf 0xf6de625a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x115623444))) (.fork (.fork (leaf 0xca12422805) (leaf 0xbcd722e2)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x42004)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xecdd2254)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d232454889)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x1015fb260)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 20 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ea1f43c875) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1131ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x112a23)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12589a)) (leaf 0x37c3005f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11e80c)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x73)) (.fork (leaf 0x1be27c4d88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf0dda3b2)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x2023846c8d1)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb6d662ca)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3605009912c25044018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe45c124e)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x15a23445885) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xcf597242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe21b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0xfadee25c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 18 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb0559232)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x13e2644b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xdedb636a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b812) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15226444887) (leaf 0x139842))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc8589310)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2a452885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf5de4258)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfa1ec3685d) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xbbd70238)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e4788e1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeb5cf252)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d45a875)) (.fork (leaf 0x16224447889) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd45a1340)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x13225444885)) (.fork (leaf 0x1d22c454829) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xffdf825e)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 0 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 27, 43, 75] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 3 3 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 10 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e4708d9)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1aa2744a885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xdcdb224a)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x11de34466))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xc458123c)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62cc558a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf3de0258)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d639471863)) (.fork (leaf 0x1f61f43d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xb956b2d4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x144858))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a468871)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b494))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd259d244)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe21b42884d)) (.fork (leaf 0x1d22a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xfcdf225c)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 5 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1f21e43b875) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11a884)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e25c43817) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xe0dba372)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19226448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcbd90240)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x3a06c0a813)) (.fork (leaf 0x15a29442825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf7de83ce)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1ec3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d88a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xee5d5254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd75a7248)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15a2ac5182b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x1035ff260)) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 7 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e21c436831) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762b45582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13225449885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xd85a9248)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae12423807) (leaf 0xbf57723a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x43)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12b8a6)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb45612c0)) (leaf 0x1622b454891))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644b889) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe1dbc24e)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19226444809) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xccd92242)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a453887) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xf8dea25a)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 14 2 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 8 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1c23746689d)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e4788e9)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e47a879)) (.fork (leaf 0x13225c49887) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xdd5b3364)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x12e23c44887) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xc5d84306)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x5209404805)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf45e13c0)) (leaf 0x1a233464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ce38c51863)) (.fork (leaf 0x10117b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11c808)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xe8dca252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c458871)) (.fork (leaf 0x19a2b446885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12f8ae)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 19 4 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 16 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1da2c4568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x16a2644a885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdb5af35c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb214424845) (leaf 0xc257d23c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f07e)) (.fork (leaf 0x1c629c528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf1ddc256)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x400708de1b834050060)) (.fork (leaf 0xfe1f43d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10a13f) (leaf 0xb7567236)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xe5dc4250)) (leaf 0x19231c44849)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd0599244)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1111a7) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 5 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 2 1 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 9 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x105177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13225c43817) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xdfdb824c)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x15226444885) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc958b240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ca2a452885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12d8aa)) (leaf 0x1e238468851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xbc5712e0)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4708c1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xec5d1254)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1141f5)) (.fork (leaf 0x1a626c4a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd55a3344)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23244c889)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x1308b0)) (leaf 0x1f23846c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 7 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1be36c698cb)) (.fork (leaf 0xfa1e43a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a2644a885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12581a)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xc157b2f4)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x70060)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10e615266))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xb65652c8)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1428d4))) (.fork (.fork (leaf 0x10915f) (leaf 0xe3dc024e)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xced96242)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xe21a418829)) (.fork (leaf 0x16e29c51827) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xfa5ed25c)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 1 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1141dd)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x119882)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x2023e46c879)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xdedb624c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13222443885) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x9a11406805)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf55e33c4)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbb56f2dc)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023fc708c1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xeadce252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd45a1246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c35863)) (.fork (leaf 0x1622a444829) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xff5f725e)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 2 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1e43b857) (leaf 0x132834))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4708d1)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2744a885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360)) (leaf 0x2023045e841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3105209411821441004) (leaf 0x11de34270))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xc3d802fe)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf35df258)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xb8d6a2d2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xe75c7250)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x19a32c2684b)) (.fork (leaf 0x1622a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xfc5f13e0)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 2 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 15 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x10c177) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11a804)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xe0dba24c)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15226448889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xcb58f240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ca2b452885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xf7de825a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11d80a)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x5a034)) (.fork (leaf 0x1ba2744681d) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431825) (leaf 0xeddd4254)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124818)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21b434851) (leaf 0x102dfe260)) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023c4608b1)) (.fork (leaf 0x15a2ac4582b) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a25449885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423807) (leaf 0xc057923a)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x64048)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf05d9256)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb55632c4)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xe2dbe24e)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xcdd94242)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2a453827) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf95eb3d4)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 4 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7c8f7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023e4748d9)) (.fork (leaf 0x13225c49817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12689c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14e25c47887) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xc6d8630a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11221404805)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf4de23c2)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10317b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xbad6e238)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc788e1)) (.fork (leaf 0x17626c4981b) (leaf 0x14585a))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x123896)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca38c32863)) (.fork (leaf 0x1d22a452829) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xfe5f525e)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(prev h 6 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 3 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1f43a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1da2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225442815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdbdb035e)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x18a25446885) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19216428849) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc528a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf25dd3b8)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1762744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xe65c5250)) (leaf 0x1a232444849)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15a24446885) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc216428849)) (.fork (leaf 0x15229c52889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xfbdf03de)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c237c6b89f)) (.fork (leaf 0x108177) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x16e2644b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe05b924c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13222442809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xca58d240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf75e725a)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1de39c718a7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13683c))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xbd5732e4)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x4c018)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xecdd23a2)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a626c4b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5246)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x101dfc260)) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2744c895) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdadae24a)) (leaf 0x1121bf)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d2394648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf15db256)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xfe1f43d86b) (leaf 0x134838))) (.fork (.fork (leaf 0x10413f) (leaf 0x11b806)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1288a0)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1121ef)) (.fork (leaf 0x19a23445885) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xfadee3da)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 2 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3846f8db)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2644b887) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xdf5b724c)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19226444887) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e21c07807)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf5de43c6)) (leaf 0x1c234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1d43685d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xbbd702de)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ba2744d895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12a824)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x19231444885)) (.fork (leaf 0x1d22a444829) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10716f) (leaf 0x1005f925e)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x108609264))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c237c6e8db)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3105208c11021441004) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xc4581300)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1c62ac51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xf3de03be)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ca38c51863)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb9d6c2d6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x129822)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a458871)) (.fork (leaf 0x15a27446885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd259d338)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xfa1b42e84d)) (.fork (leaf 0x15229c44829) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xfcdf23e2)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb3d60234)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13225c4a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12781e)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a44c889) (leaf 0x124641274))) (.fork (.fork (leaf 0xe218428849) (leaf 0x121812)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf85e925a)) (leaf 0x1b634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23c4748e7)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe57523a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x5d03a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xda19431845) (leaf 0xeedd63aa)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd7da8248)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b428831) (leaf 0x103e00260)) (leaf 0x1b23244c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 4 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x388456c8af51fb62c747efcb0b13862c327edcafb160d38865938b25159e27045684fe19fba3f8456f4fdd9fba38ac5644fdd9fba3ea455c4fdd9fb23f745544fe39faa3f8a7eccfd51fb22a5a7eacfd51fa62a0a7eacfd51fae3f445368a6f14c6299452a8a411476269c51e4fe39fc63f647ee8fe11c563ea45918afb160e2c845868b0b152e2aa455c8ac915be2bd456c8adb159e2b445638ab7154e2a545468a8f01aa15b44bc4fe19fc238ac5654fe19fc23ea455d4fe19fba3f845554fdd9fb23f7454d4fd99fb23f4c5424fd99faa3f645394fd59fae3f5452b4fd7949e3e945284fe39fc62bec5844fe39fc63f747f08e2b1f523f4c7ea8af715f22b945738fd7150a2a6c5558abb15962b7456f8ad115922ae45548a971506388452b8a6d14ca14fc4bb4e21949e38845284fd79fb23f545388a7314ca295c76f8a509fc73f8c7158fa91fc23f747e98fd91faa3f445708ae3159e2b2c55d8aab15322a6c5468a8514e229cc5318a59004a28ec5204fdd9fa63f745434fd394f63e9c53e4fe39c563f8c5664e2b957e3ec45604fe39f523f8c55e4fa9955e3ea45584fe39fc23f8c5564fe19fc23f7454e8a9f151a2a1c53d8e2b14f93f8e7f18fe115413f8e7f18fd315153f8e7f18fd714f13f8e7f18fdb14c13f8e7f18fdf14993f8e70b8e1514713f867e98fdd15113f4e7eb8fd314ed3f5e7ed8fd714bd3f6e7ef8fdb14953f7e70a8e13146d3f767e98fd914e93f4e7eb8fd314b93f5e7ed8fd714913f6e7098e1114693f667e98fd514b53f4e7eb8fd3148d3f5e7088e0f14653f567e98fd114893f4e7078e0d14613f467068e0b145d3f367e68dd69f9f37547e6c98d1ba53f067e08cb89f973f0465b4fc99f8232d27e3cfc119653f167e08cb09f8732bc7e0c98319593efe00489eb00153ef600489e900153eee00489e700153ee600289e5000d3ede00289e3000d3ed600289e1000d3ece00489c700153ec600289bf000d3ebe00089bb00053eb600089b900053eae00089b700053ea600089b500053e9e00089b300053e9600089af00053e8e4c78985133d3e864c6898313393e7e4c2898f13353e764c1898d13313e6e452800a9f33228c0054f979142002a7cac89f00153e4e44e800a9f23226c0054f8f90fa002a7c6c87b00153e2e43c800a9f1321dc0054f8790ea002a7c2c87300153e0e438800a9f0321bc0054f7f90da002a7bec86900153dee433800a9ef321940054f778016218c0044f75801621840044f738016217c0044f71801621740044f6f8016216c0044f6d902a001a7b5c813000d3da640880069ecf203c0034f65901a001a7b1c80b000d3d8640480069ebf201c0034f5d900a001a7adc803000d3d663f080069eaf1f7c0034f558fba001a7a9c7db000d3d463ec80069e9f1f5c0034f4d8faa001a7a5c7d3000d3d263e880069e8f1f340034f458f96001a7a1c7c9000d3d063e380069e7f1f140034f3d8f86001a79dc7c1000d3ce600387bf00093cde00387bd00093cd600387bb00093cce00387b900093cc600387b700093cbe00387b500093cb63c980029e571e440014f298f1e000a793c78d00053c9631c80029e4718dc0014f218c6a000a78fc63300053c7631880029e3718bc0014f198b42002a78bc59f00153c562ce800a9e27166c0054f118b32002a787c59700153c362ca800a9e17164c0054f098b22000a783c58f00053c162c680029e07162c0014f0189fe001a77fc4fd000d3bf627d80069df713e40034ef989ee001a77bc4f5000d3bd627980069de713c40034ef189de000a777c4ed00053bb627580029dd713240014ee9898e000a773c4c500053b9625480029dc7129c0014ee1894a000a76fc4a300053b761e080089db70efc0044ed9877a002276bc3bb00113b561dc80089da70e440044ed1871e0022767c38d00113b361c580089d970e240044ec9870e0022763c38500113b161c180089d870e040044ec186fe002275fc37d00113af61bd80089d770de40044eb980120ddc0054eb780120dd40054eb580120dcc0054eb380120dc40054eb180120dbc0054eaf80120db40054ead861a0012755c30b00093aa618480049d4f0c1c0024ea5860a0012751c30300093a8617680049d3f0bac0024e9d85d2001274dc2e700093a6617280049d2f0b8c0024e9585c20012749c2dd00093a4616d80049d1f0b640024e8d85ae0012745c2d500093a2600282d3000d3a1e00282d1000d3a1600282cf000d3a0e00282cd000d3a0600282cb000d39fe00282c9000d39f615780009cf70ab40004e798556000273bc191000139d60c780009ce706340004e7183160002737c189000139b608980089cd704440044e69821e0022733c10d0011399608580089cc704240044e61820e002272fc1050011397608180089cb704040044e5981e6000272bc0f10001395607780009ca703b40004e5181d60002727c08f0009393604680049c97022c0024e4981120012723c0870009391604280049c87020c0024e418102001271fc07f000138f603e80009c7701ec0004e39800201e40014e37800201dc0014e35800201d40014e3380c20002718c05f000138be02e80009c5b016c0004e2b80b20002714c0570001389e02a80009c4b014c0004e23807e0002710c03d0001387e01d80009c3b00e40004e1b806e) (ReplayFast.packedGroup 6 0x25e42c189f90b0d467645c88b71f45466e205840d0d1d46660fc897ca32f230c4638fa2a32b08b413351938336461a85ac5bf216946462058470a31f26044b9918d8c961c7a8c5c98b109e288442b51238b5616e489151898c8219348c3c3ad02c1461631e8649132d460e0d1864104bd46063978498a2ff114c8bec9df08e145ee449889502c145e611c822d2262195c4bf5177915e192c310517583360ed40b051738232049c89a50b792fa42dc35a5171915618043114ebd82c23af41cc8fa0a2df0734476868ea2db198c32b912ca2d707dc4be5169932225847ff4ffd9322258c7fe4f91911a22142f48fa30c423e44315516792ea26ac8b2c03112e9458e4bc88230af945668ac8d56a2af455c6d35161a2b235628afd1591ab545768ab8da8a2b725e440d855f0b0145666a98fb71aa9455e6d18fbd1b4945564be823103ed454e22d8470a2a344bc7cf865b0d2d453e1e483cf1f42188c7de90ed8c0243b28a6c1691396058a8a5c3ff07f605928a4c32d06220d9a8a3c23112fa08c4116823912fe195c3595103a20635aa8a2d1031ad9450e8818d6ea28335ec19f8d7ca27f37041f38dc2a27b07444bd5119a15223e488c8992a277156488f90f51f6e3e7289cc9790ac620742c0513785be11c47568f9ca26b0f741eb8fa0a2671bdc39251318daa25fa897c5090a3e3e7a896c1ff12f944ae4138329131144a67da840905bd449e310862b1f2243b2892c97b08160742891c3ad02c544667db9118a1ff264c24590ff07ba3e82890c8971132058a88fc561019625fa88ec71f1301446e320864d02d1446619982eea22f262c15d8364a22b0a7c4c351138ad63e7a888c6210c563e444598fa2a21f41bc4968f8111123e8a886c19d0c8a05a274ac9931d2a3a5c247510b932224c44768470a213189c5008624a20f180c3718624a04325fc4be8669204144162e3814912f9440e6b38fb91ad144061188268a1ff122c76d848ea1fb24cc4c850fb8b72073434750f993161ea440c885121ef20e47cf50f5903a20947cf50f3823204c40b44f23932625744ad8f231e5a265a878cf590a6a3d4c4be823121df256c4c950ed8bf23e8a875c6570d2943a63fb90e0a1cf3fb4289850d01be43960338974a1c724c4513892ca1c31ff4400898721bf0afc1b050dd8cae1b8c34a50db80ca018c4ca50d992c61fdc49950d19f7622b486850d79326255c7b2895ca1ab057c0b08e5b21a73b347d050d18e7621aa867cfdb06c23a747518f9ca17f0eac85f50cd9fea1012865c9dd080943267a990c79de63e7a862cf531f3d430e4178f9ea18322dc46190bf857e101285ec97d0cb2172c35a50bb92fa1fc43f490b99f3e196c29286b2a16f41f485ac5c51f4542ce442888d1f4542c6114897ca15f08a411f9014a15b17ec3028fa2a1571ec4163898aa153240c47d897d085a264a853c45308e142961958327109e428e3cf8988a143262c1b0909f86420c744bc909d89ce262284dc5b70b4e3e8a84cc8511315425e2d785a31f45425622a893f1325424e0b6816f1f4142460a1839d02cd423e4bb85250a0a152a846c4911325422e7de8fa0a11316ac3018628a10f0be41798f9ca10b075c4bd508392ee012c02889752103144c2a2507f891e264a83ec97d0b7e196435a507b8a261a3a83cc71f130141de07f90758e3e2602839c96f12da2604838c0ff131541be4c88933144624c2836c2a1130d41ae476841712f541a64c0819b04cd419e7048e189fe73fcc69950659fe634c2831cff31a5d41867f98d2c9fe33fc45f7505f9fe22fb282ecff117d5416e7f88be8a0b33fc45f350579fe22f927f1cfe316fd3f967f28b6aa0ab3f945b450539fca2d9a828cfe516c9413e7f28b629c4338845a5504d9c422d22825ce21168d41267108b44a08f38845a14fe19fc22ce2822cfe1166d3f767ee8b1aa0873f7458c4fd99fb22bc2820cfd915dd3fbe7f78ad4a07f3fbc5694e2b9c562b1281ece2b15853ea67d48ab4a0773ea45594fd59faa2a927f4cfe9152540e67f48a909fa73f4c54050379fa629fa7ebcfd714a940d67eb8a529fa33f4452150339fa22902818ce0b145940be4c788f0a05b26143a0502b931e19aa814c98d08c1409e4c68430a04b260c153502393060a3a810c98d037d407e7a188191f3d40764c5884f10a23d0c50f8f9ea037076c4bd501993160fd42408368a02f262c4c98333091e123474b83f506d140563928980a02712cc2609011806a25d2807c657201a10744be500d8cae198c805c1fd12f940264bd86ef200f16ac347500581fe25dc4bc84bf0a1a1512801c3a1072a0f0c7d050019fda02642a284b512e93ffe4c88ffd91f224ba7fdc26513013fe61b08e9506c93fde4c3826d056e0a6a7fac3db07c23e827f9cd291f5e34aa7f8cbe11f5a2f8a7edc36313153f867ee8b1f1fc23f6a7f5cfb51f3d3f767ec8fdd1fd53f867ee8fe115e93f667f78fd915ad3f767ec8fdd15b53fbe5678ad11fdb3fb44bc851112ed3fb604e89750a2e25da7f5caf315f62c127eccfd91c562b1a7eccfd91f522ada7eccfd51fb22a9a7eacfe91faa2a527f4ca8d151e3f9e7f384e912f13f9e03584e512e93f8e7f28fe316d93f965af8fb316c13f8e7f18b4f16b93f8e7108fe31699388659f8fab16813f8e7f18fdd1fc22cec59e8b25164e)) (q (ReplayFast.packedGroup 6 0x2ffa9a3d2d319254d169638df69fcb3f945be5343a4fe377a9a0d2811bcd3f8e7f18b96a67f18242fe8fa2a67b045c0918fa0a153107c8548990a6770c942298470a67326443fb8932a66f48541105335a0d6102c496533392f20c5406180e4a66325ec0e8912520d624b2997c97b013e4212996c44713214cae07f898b26531fd44bb53278ffe25da992c8f923a548ae4bc8fe709c648aa991c12112e94bce4bd8fed0a164bcc0e853199fda4c62990cfe123c14c7e2598974a63b12ec2568996a63723e44c953198d1204b40e853178842113298aceff1f3d4c4e0af812321a94c461148266a61f08a4117899312fa23e44ad530d9e223e8a86fc98b01fe437a985c97b0cb6141434b53099f2e3e8a983c99308a625fa951c97b0cb64a8a8e8d1d108f2257a982cef91dfa44c2981c5ad09be1882980d1251cbe421297fc0951f394bf632b8696a5f711dc4c991d125da256a97cc26d13114bde2ab855f1f3d4bd607f8978a5e704ac4ba52f18ca6194413352ef893a25d2976c2330e1225f2975c991076e110a974c5b10b5644f2973c36513154b964c883ad08854b8e34b897aa5c325e405d809501c14b5e25984b7023a4b5a96fc54712ed4b762fc8628a5b725dc96cc54523f2143c91c4fe192ee15142a787e90fe23f8296bc19702bd41161b3898a9fc33be47cf5033818e3e727e8d21d1325388657d8b029fc73f8c7f2cfe51c422d3c5ad4fd79fae3f448188a2b145240cc51d89a1147938867108fe120862c345859045164a270c59352d597e206845f952d3a5a625fc96a8981190e08bc64252d3a5a6264c643870719094b56643920519094b4e64391fb19094b466a48fb51a954b3e96789791ae20cac6b952cf9ae644ac6b852cd9b363eec6ce52cb9b5a497c6d552c99b663efc6da52c7a58e25fc6f990951be14b1e6f991db1be14a066f08de325024a468e88992a5034a049488990a58b06940eb52c39f4244d41cc8404a58306b40e952bf8a063e7a95ed13521193a3e4bc80e301be26f41b083651ff23a3c95dcea91f394ae601989a900614ade0218994a56b050409c8994a56732ec3988cbca5633334667874f0e8e265a957c16902be4aa61d1920ca307460c95452ad920243f2955c8f921f94aa63208980a4873a247438e8324854a9e9068160a54b25f474e8e9b03e94a8e2828692a5431acc4be529f92fe159c3309130a53b262439784e30f0d4a6e2d586210c82191c1318980a53319048dc528392fe1bc494152979302066c93a52959f723e7a949c65d037225f2948cde1083e378a947c69712f54a367008e02a517107422452898e921d148c25287817a031c84352858cae25f2941c65722614a066f090a91bc549fe6ec906b1bb549f632b920ea4f7088c4bf52799c9a3e7293bc54912ed49d612f8980a4e704cc0978994a4d349a44c85271850e2652937d20d02cd49b609a81431f4146fe15e91bea4d725ec0e8901b082a06a47ce52698816110a92ad2551325499e572853715cd499605082dea4c72e042e38b82a4c3170c4cb525f875e0ecc4c88899130d49764c4878514261e0a92dc31306363e7292cc49912e9495e1168229045e264c4be925591f24942929c99323a249427f4c29d134a41b27e9cfd31fd149464ae8992a49f0bf41b0524d89661262925c995008e0592924ccbb0e7e32f2923cccd199e0a041458994a48b069480d524392f248547ce809501c93f6e1788fdaa4830d941b082f7243948c6918922ea46f0afc91b8360a47b25fc90a923d1f3948fe4bf8333243a485491ec1af043948ee04a809f243948e629285351f3d48de17882f7242948d64af8992a46706b408b81d2a46326244f8878aa45f1e144c4522d92b2264a915d1a5013225d2914c979012a489e05e80e4a3f3151c4bb5205a40a47e2912cfed23bd488e3d6884ea4431bdc37e897f034a25f284ec3cd07960f3c84e8620a43f193c3258266a43b0cb41998f9ca4371ad44be521983b225ea90bd06b087e438a90ac0bb01863e72909c9910fee42a449952118f422204472520f92fa1bc435a520d827a04c47d0520b8e462602904c97b034a0762903c7690ee6265a902c23f0df225fa901c9891eb63d8c3c552018a8a420c2618986a3ff262c40c883110a547f6190898aa3f708e4124898123f31bfc4be51f78fce1fbc7cf51f58ffe1ff422251f3930203fc12f511f8192447c7ce51f19316214c7a4884ea3df04dc09d8994a3db1b7437b8722a3d725d425089ef093547468e8890912f947a64bc806901c1479e4be81b903f9401e803897aa3cb40344bf51e3829a3e828f0c58712f1477e4bb84bf0ffa15128eec33d1329476e8ec845f1325476649f845d12fd475e1b3898aa39f473c4d29010a3ab474420e91d3926a26428e8d0a9084e26428e7c9751c86392c01751cd81ce25e28e5c54f12ed47262048446a38f3db47cf51c59c86392c8098976a38725f48de8663037225fa8e0c92d132146fe3d58988a37b07ec4be51bb888a26428dcc5ab0c4146de32b865d236b08844bf51b39fce01a48bb8988a3630cac19083271316213c8d7c7a5131146b63258728a357264c4b288f90dfa2572835c40d20d626428d4c9930462107483f51a79322224449651a581be25e27bbcf771ede0f9c8cb8992a34725f432b87050d69468614d8986a33f) (q (ReplayFast.packedGroup 6 0x4b469688d7ea07b4b446c14fd59faa2baa7eccfd51fb13f4e7ea8fd2a68b37bc9a252c79bda4b1a7e6cdd11f9938ae6e78fcc9f9f37347e7534f9b2a4d3a81fcd93269d4d566a093549fdf34fc9aa4ff39a4e3fca82bcd251fe541966919064a6ff348483250639a3e418a9becd1d20c5418668d9060a6d734648305369a6d233b29a4d34919a94da69a48cd0a07740ec6615349a07632fa7e0ccab1f814dc66548fc09f97329c7e552d3994a3f2a7e4cca31f913f166508fc89f8f327c7e3536fa6de3f127e1cc9b1f8940ee81d8fc2a6df40ec64e535d98ea4d729adcc7326b94d7e638935ea6b331bc9af536198da4d829a3cc6b26c14dce6349372a6eb319c9b95159a2b24dd29b6cc6326e940ee81d936ca2b340ec6325363989a4d8a8b0cc4b26c54d966249364a2bf311c9b25367988a4d9a881cc4326cd4de66209378a6f730fc9bc5145a28a4dea9bbcc3b26f540ee81d9376a28b30f481dd03b183d450e611903ba0763012967d03b18113fc65ee8ff0a6a72f7c7f8505f97b6417a9a8cbd920bd41765eb905ca2af2f5482e505b97a6416a82ccbd120b545768ae9058a5ab2f3482c503ba0764b528aecbcf207740ec5da52cb977240ee81d8b9aa69b2e7c81dd03b17094b265c4903ba0762dca828d03b16ed41565ac9054a0a72d5c829534ba6964142827cb5320a140ee81d904ea69740ec5aa504d966a413293fcb332099412e598904aa0932cbc8255343a6864122823cb2b209140ee81d9046a6872cb481dd03b161d388681d8b129fb33f647105041a082388281dd03b15f94a06580903ba0762ba27e9d03b15d93f5e7eb8fd2a7034e047e950679c0e419a81aca2920694d0651590349f9b3f349a04fcf9f9e4a027e6cfcd26853f3e7e7927ea69f4d3c9a552cda59a4b229a7d34f26994b3696692caa69f4d3c8ae52cda59a455a9a7cd99269d4b366cb92cca6ab4d549a85357a6ae4d4a968d2d1259d4d569aa9142a6af4d5c8a252d1a5a2440a9aad3551ac94d5e9ab8d62a5a34b446b05355a6aa457a9abd35722c14b469689158a6ab351c9aa53579a8a4d5a968cd4325a13f0e64c8fc2a6bb4d749a3535fa6be4d629b0d36126b54dce9b9936ea6eb4dd4969536da6da31849b8537798724dda7f8cff12691417e82f9368a0bb41749b5505ba0b64df282cd05926fd4b5696a8bcb20ad413e5a8904ea08f2ca48234fd59faa3fba81dd03b207d3f567ea8e2aa07740ec81e4fd59faa3ea281dd03b154640e45339036a06b40d48188a3ea87b0bfca1dd327130d50e67028e0720cd50de39493c6a29f0f0c8a75151a2a225ea747ce8f131548069008976a48349044c54ebd9d7a05a27c8c5e31f21443e8878990a14b0c8485250cfa19e262a870d0e1131549967da9264a457139c91552f38a1a4bcaa1ad2c512f54c3e116930ea46748cc4bd51b380ce46ca8f6d1ed1301485e92f9216a41703fc9055433a49e262a86ed0dd12f5436686c8990a8633f9c03752b9a57225d28e8c443132147668ec91d0a85f075c4bd5167a2ce40428a4d149131550b67dc830ea8573ec404854299f4a0102a13c22512fd509610f897ea8473ecc08a542183ea25f2a0fc48b1325507636c897ea8371c8c4c054198e4e2602a0bc72113015056367897ea8271b444bf54118da625faa07c29d130d50362218990a817255c4c9540992aa264aa03c58312f150160178974a8071abc4be5401925e26429ffc93713214ff636b897ea7f71a444bd53f98d6e25f29fbc6b512f94fd6358897ca7e71a544bd53f18d2625ea9f7c57f12f14fb642b898aa7d7214c4c553e990aa262a813d0a9204d3ebe7d78794a7cf1e244c453e59f72205a9f1c78313114f867df88a6a7bf1d7c4c34fab9f5603d29eecfb705dd4f6e2468992a7b308744bf53d78926264a9eac78713114f4e3c58988a7a31d8c4c353cf9f7621aa9e6c49b12e94f2e0ea897aa79309844c053c784ce26029e2c44b13214f0e2248990a1c7438c4c853c1926226429dfc25f13014ef61328980a7770da44c553b98b0225e29dbc57d12f14ed62c28978a76712844ba53b1893e25d27fccff913154ebe0718978a75b15144bb53ab8a9a25da9d4c68f12f54e9e0728978a74b0d844c553a39f6a0b7a9d0c0e112f14e7e427898aa73b152c4bb539b805a25d29ccc761130d4e5e3ae89869f131d6c4c34f979f2e3e229cac1ab0cd225f29c9c4b712ed4e464c888e91112474a84ac7811311476e8ed909512fd4e3e44788871f454a467da87cea61b232c46489969f133e2498650a9a1524a4298ac57d23c23cec7b09314a71b0eb40af538b92f6143480453899f7a0e4a9c3cfbd073210ac1c953859f5a064a9c1cfa70ede132a7ebcfd714d54e067eb8a68a5ab4b545fa537fa5aa2fda9bed2d517f14dee6278c52a6f3313c62a5377989e31429bacc7718f54dce63b8c7ca6e331dc63c52d3a5a6322a9b7d2d319194db69698c88a5a34b446a652cfa59e35d2966d2cd1b3d4b2e9658daea5934b246db527fa4fe3772940d2811bc94b1e9638df4a6d74b545fd5369a5aa2ff29b3cc4f18ad4d966278c58a6c7313c62d536198ee31fa9afcc7719014d7663b8c82a6b74b4c6475359a5a632429abd2d11a9d4d569688d50a6a74b3c6bb5351a59e35e29a7d2cd1b414d369658db0a6974b246dc5349a5aa) (ReplayFast.packedGroup 6 0x4aa6326864122364aa40af4e4192f625f422d81a52412406c2098415241a44b48058e411d423e72a98d39309660582a97c3b1130d54b69c981170242048c4ba920d09663af2a95c25d20e954a64bc86e125ee4782a93c9790dc24bdc8cf552593161e94a3a50e58a1a144c8728978aa47298c9c98a64aa4330049498c02aa3f340467f95050ee214842958f9eaa3b370c7fa8dc0aa0b340467f95050ed6265aa7fd4ff13154c1e37a8703260d546e5c1813f170152fe20894bea4e309fc93855198a2612d49d650c3906a430aa8bc97d284254569ce95138156028c7ce51e393161e7484c8f2d11c9441688291e29ceb39f44be80bf242a4a9473a814713294bd639494170dda4bd2a88cfb3232d543e7648fa0a9eb0afca7a550da76e4c6431054ad8c524b74a56550b932223a444691c0aa1313548568626a63f3fb404c931f2759541e58680c516155416680877719fd540e6678289199954068de8ed1225953fe9f48a19213153f62d485bb23393c3e7878f0b27ed431677c90c4a8a7514c81454fb912245a2a7cd20d22d54bbe4ba92ef13e24ecaa7bc8f9254153d616382bb29d22622a79d23912024a82a78c8ab0c021892a77cf0d0c025382a76d01b02ce53ae73290d2a9bb1cbca6e54e9930e12d43978f88a9cf4e9c10a942ea9cb262c9d292e71d4e421aa70c88329c1538e0d3901aa9c3222c7d154c1931652f415f8ea7274a3fe4a6054df92f625e404a93a71c9a50baa6ecfed0132496295fc515257d536e36f897ea987262c17994c2a9b3261c4c888832802535e7c59396a9ab23a444594d38e5a4f3aa5ad4b513213ba61ca83a11f414f3692c93d5279a12ac7748996a9a322a47d154cf9af652a46be54cd9b86465c6e05181a30225d2a65d1c11f0243f2a64c9910ffa469a91bd2371315525615f8986a2bb25f419a91ef2549460625a9180a59f138c8bb54a9908e52a2a20cea1225940c61d4839f1f41531e9e6873f298d4d2e6e188bf1b813f5e8288fd72092414c5bc934b209e2e849b79059206241545bd8b8f174e3f948268b9517523fc45e1935128824b3c5df9157182a30448ae8c2d185230949ad936526ce4de49b89359268e4dd4a2192d31f8a3f1c6648cc7198a337c66d8cd719ee33cc67790571a1e342ca4a54c7a3d64ecc9c991a0a86750cc4c354c593160c8405d94c5210e026c89454c5931602ec90a90872987475c74d93c4a9830bdc7ce54bf84e24e8aa5ec98b23ae275c97354bb8fe23e7a95acf97243551e64c58e57016251e2a29d453049d49ce93992b51f4152e69068e4d1c8e5082a5bc06524e63e840a0813921b552d647a8883280152ce4558601221152c644194af91fe4f02a56c6011f45521e4bf91db2922521aa55c2731f3952a64208f9ea937526c4c554a7931625e419082bf1d1d52967538f9ca947148c7cf54a186760d044ca549f9a125276680877119fd525e6708cdd288e525aa4dd21d23ad526690a9426a92f33dc6798d0d1a1252569bf9493a6fa34f469d944b1f52363c81f54918de21bf49835207a40e4f82a47c6632825523622784592917264c37b897ea9131c043799306a90f195c9fe54859316493e15f924ea9073b2c7d05481a41a059aa3fc04b12e94e4e026939312e951f6049809b1f3951ee4c5921d28f3421c8eb54778762057aa3ad0991ea24072a39c3010ff22642a38c2c3130d51be4bb84bf23f151b626d8996a6d34da46834fd599d6341aa26cceb1a054dde6608cd29f87330466c536da6da3f0a9bccc2126f1450e8a19376a59330849bb52d5a5aa301a8aed15d18194d369a68bb6a28b2e745db5159a69a2ef29b7cb9d177940ee5ba8b86a09f2dd45c65343a686413a823d047209d4da69b49349a69240ec9b79159228a450e8a192cfa59e45768ae92cba5964d369a69051a0a24b228a7c3cd229d4146828934ba6864d2a870c7f721c14d0e7109342a6234c444c04fd79fae51329c0d3811fa941069c090409fb34e047ec546ba70251329b4d38126d14d269c09348a0774e0481d536fa7024dba8acd38122b145169c09144a2874e048a152cfa7024b3a8aed38122b94b2e9c092caa69b4e049a652c9a7024b22828d38120a14d2e9c0934aa6874e049a14fd3a7023f4a940d381250138869c08e20a89f4e04a27546991a21d0aa33c8d10c19519646885d4a8c724343365461921a174aa2fc2550551517612a843aa8b70d341a55459869a02baa2bc3f107dd515621a8432a8a711a4233545188d206027eec46508c53f667ec8fdca89b3f6458a544f9fb2513a820d04128993f4e7e98b10a5034a045884fd59faa2c42a27cfd3162d51367ea8b169c433f547105345a68a37f27e6cdc91f9938ae6e48e2aa073371c715534fa69e36fa81fd03f1b7d4d569aa90389fdf3fbc81c544ba6aa3612a24cfef1b093fce6898ff2a0af344c82b54479a22415aa22cce519f5510e6718cfaa6bb339467e4fc19f82332a9b8d37119954d8e9b1935ca6b74d8c9ad5161a2c24d6aa20cc19186150fe60b8c30a4ff305c6194ff1978e3fc29a9cbc726a53f8e7f18baea09b3f8c5d65043a08641327eecfdd24fd40c6821927e9fa73f4c57f4fd59faa2bfa940cfd5250140de6ff8e02a06b28ec81a503d947a40d29a0ca3d26814b369668dbca6af4d5c81e5039a6ae361a7d4d3571b01)))) (q (q (ReplayFast.packedGroup 6 0x58d6b1a897aad5f3be4b56cf611f3d5aae976815d04d15aa6180943aa6535a4c9948986ad4f4e7c8f893eb0fd655b2b52d1fb13261bf437b897d215e25fab51cedb2a1d5a86876897ead3f004c4ca569d834618a2b4dd06b23b611c2b4cc50d27e14f2638386f727915a5e4bc92f7280d5a564c5879f27d95a4e0259476ad2339647539453a8a6092ab47c5ff0bea265ab46c069064e46927bdcfe709c63dec8d2568b81fe25dc3fb85192a955a2685488f921195a1e3b78767132d5a164ba882f106a4afc9d992590aa25a0e39c8efb21855a064c988f92815434e76e90d2acff477c4c3567d92f6102c90c567b91664f3ab3cc979276a27f49db567592ee142cb3a567792fe50445059412aceb12cc9d65673a4723e7c4809146ace309dc3988986acdf34043ba8cfeacdb113c7d0566ba7da48bc7a98f631f3d59a67a98f091f3e20b44cb508192ee12cc840561fac3e195c4bd5667a1524f02b32c987202250149c987311f11598e3959290acc34dac830944dabb65132821c321064e428e851898aac87264497582fb2c853f7e7f68fe70aee4e827f1d0c527d14e560d8939512fd41367f2904d17323f8c5c089c917053f66a918fd9164e2c947ef9042abb73454aed8d16acbf3574b2f89871abe5984a39898aacc33574a1e8d5eacbf35749938d5eacbb0f3c6dd4fe59fca5756aea897516e204a45b755d596e216f45b74fe397263f8a821d46b208555c6ab895d5130d596e7af8f9e9e7f3d0c79f9258acb312fc9d6565782ce26c40b456558dee1ca2b29c8f72801594647c9338ac9f27649e1564d93da4e72b25d357269e363c6c88d8b2b524b42b24cae52a262b9ab23c1a72c8b046c0ee564385ea3e72b20ccbb04ee32f2b1fc987098212cc750826d12e94cde99b897eab4f449cad3862aac7b0afc161939e9c4b469471293a6ac7705e44bf502f8de21ca295ed2bd132551a6a3488f3205d58e68a292d4ac6f3fb42899330ac6b026489e544f95f6513ab19c4c1096658c64ba826d273558be1928f9ca3fb1fdc8fe90e0ac5b386c4ca562b8ff61fd4a0696298756261ab13cb0d0ace2c2ab12d4111dfe4ff2b11c9870f3e53a2ad0c9932aee5682b10d23924ed587e9ca8657203558764bf90ed27f9586eac593f6ac33474c50b90fca9c7045ca715617a67a3b2480556158b5a25d27bdc32713114bb68fd92ec9ef33de47bd56138dba25fab08c42320154f2e0d393caac1f188c4ff8624ac1b19849f8560b9da24cf2b04cf51228d57461d395d0ac0f06b4b02c11b20353bd69db8ef52771580e76a950eac0305e4a1255ff9e7a3d3497b55fd84ee4682afdc1ad243157e639d93ceabef195c85b55f5873610648dd55f39096502c854891d237557c66e195111b81512e6708cf71a1a4dfc82b8d3d2896525c81f8cc51b1e3f1c7d493751a764dec9be8c251a12302c679905919b62eec6678ccd0e9a54d2aeec98b1b125772af7cd37215634d2a88d5111fe957b666789d5199957ae65d827b197957a611493bcabcf106c9eb55e5961a15845855579a6ea2eec9bd95791849578e20d8f9cabc335ec6be95df868a0d0c7ce55ddab52525aaedcd0113b633fa78bd0c327d547ae8f58f170c4557664bd81212279575e4c484e32b11575665d87351979574e39993ceaba30e747d055cf92f6047489e4f87a45a3e1c87755cd999e0a1466655cba42a25faae4d215275d571e66b8ceeab8b25fc80d93d91cba05f4ae1d08b267d570676e8fa0ab7f46944e180e8ab7b06bc84255bb91f24fdaacdcb8b2b3556ce2b195b2ab1326243cf9588ab7323e48e954939f8633d4687937f26ee33c46859492ab6f26040cd93c6ab6b16d44ba55b3a23e1564ad8cfb71f3d568e09281212b461882ad7c6cb0c4556b643f88ff23a556aea708986ab5335ec41f8d7cab4f4cfc4bf81a524f556967f381830c41568e26f8974ab43430c877559f85762622acec8f527fd4bb69768992ab171734ac5559b97422eec82c5599a4be059aacbc5070a3a3e7aacace9b2379564e77e8f4d1f3d564647e8fa2ab1f2e0c9368b80a18b3d9c862558d9af635f419783371f39562e2e58fa2ab131cbc84a558793161e7c3f9939eab0b262caa887e31f3d560e7118994ab0306ac0d29130aaff25e47cf92f70a0e4782abec3df07b23e82abdc5630ab23e7aabcd059181555dea018efd27ed55d681c9344aae715542ae8996aae332ec1378cbcaadf2ecc0b88bb0aad7225ca4a4ef79dee55aaab6cf671f3d49862e09260aad73bcc95051e792fa24047a99402a01b40348f3897eaad325e490a93a6a1cf439cab3c50d12f155964be92391f3e199c9fc55638dee48844bf823f201555867f693acaabf066c134555d93221884893888d1ef73dec8e0555b84d64e8aaacc3212362555e3fb898a9fd33fa44c3555591d6207caa9c739252155464c590c329fd553e4bc84df2a9b142c9db554b9316430c9f4554989824eb2aa3c989103a139c2c495459ed649727c5cccf25623e2ca99554387620f2c8518986aa83261c26f84e712ea26247fbc04b1fed54fe4c991fb283d54f64c594ff0f3e54ee7a9901caa7347ec4c95537a136186c307876d27c154d65d9933f176154ce26a90ad0c45476676491d92a223e82750c98705724682953c9a3024e4a9a838c50b0a0614544bc90c320e1) (ReplayFast.packedGroup 6 0x34ec9aa8d0526d634e49ab934f1b1e36446c4914125a15c5e9aa9716acbf103c17c831704f24992b8bcd8b1316372c9ab8d8f269e5c5c9668d8d25a245044c990372cbe4d12b8bcdcb1c564d14a1c90371bf644fc9638dc51f9d5c567d083952e2710649e1508baa6a5b9c8455639a6ea4dcc62f92c92e0a58e2b88cd8d2e1f4b346e256b392ea40f400d9340a0a7414cb59570d803250aab85c97b0b5640349f95709828a3e82b83c79b27d95c165d9860317615bde69e93551f525bdab0bd617199d58fe25f898707560bf4b1f57038a1e3e7ab0bc74d1999434ea2a83489dbb045c0918edd21a6585ab80c7fd12ed5bee4be83d72df540b64c3898904de40b2b7fd3932ac15bf6b479412ac6b25ec0909634adf744d4ab8d20d034e402aaf5d5eb2ae225d2b7cc0971f395bde6c7903eadeb4e3476290d4ade72e0cac58b80ade34eb4a9dd53b23f14c8e9c984b526464e32b77d3ad1de647e2b76d39326255676441959cadd708c4adb55219802300ca90866312fd5ba632c93f2adcf2ecc5d896e58c0605f44bf56e38cbe4fcab70c97d27f228349fa56df872a108c9e153099f0e4c2491656dd8f3e5b02b6dc231242e264ab6cc01912e95b5e1d6940cadab363c7158d8d25993926724900aada7372c89f9038ada3333c3a58cccad9f25f432b93f8ad6f262426a96b6ad9b0bf49755105a20a2e02b2fd3572cbe363c81c8e2b259a370c6c689431afa4b42b65c9770a1a4eb2b64d6372d920f2c4c456c98f3e262c07f819b277d5b1e2939294ad8b08a4134550f890e1012ab3c99105e6106c8dd5637ac6e066cab350438352487487f5637ac6e1c6c4bb84bf23964eb47a69327142a1fbc4c5904301fe25e4b5c84e707962622851c9691325410e4c590ab274a42848218323276d5aae7f391a4aacf3fb4b1b897721562384ab396ab1322428c4bd91250816543c84250a38a1a25e407f83cb21455aae12d8fed12ee12fc44b87fd12e225948fc898b1de603fc802897912f6143cb3a89752bb20484835840b20364f048548f591f3e3ee420a841308de11ac80b92bd03663e72ab3c3cd2c6e25dc25f95670ffa25948fc96ab1325559e4708fed0e3642ac4c8956712f6102c89e90852a1f397c1d6840527860f241e1950eaacf3fb4286897920860f3c8d28fe725315aae7f6871b2d5625ec2868979208646947f383cf25315aae38e871b079e0f2c4c4879f13165aac4be956725325b0e84f922aaacf14bc29483cb13121e7c4c587970f460f3c2a08fed2156559c821922b1ff24b9c310960f065a16c42d7913d20d6102c20a846b1322225c9e088ff2d1e490e99f923caacf0f2c4c483cf1de615047f689790a1e427427385b1227a41ac2058991112e4f047ac8f9f21ea5516aa293b8ad5708c41345055a47247e2b1bc9772c6e41544bd86410dd21ca42d584bf2d564eb48408fed0a1a25d44bc90432d1a469487389891fce22d431056ab8b5642ac99387fd142a2644b5593a52336410cab356bb863e469282ac64120aa2644b5d87292c6e42ac37686df12f225fc8219243232253943cf96c187962622b5dd63725da066c13456abad56503294ac539252a544a771c6f112fd3c964c888970ffa4702b1bd63713223c94b548ee32d765032b5fcfed0a1a4212b5ed5d912e95aee1d689909dc758dc771840b13213b9e37886f712fa10744c94f2592ee12fc9d68fed23f23bcc771963713220f2c4c4953d01fe40144bc967512ea04848924ee392ee12fc4bd86e91dc647e49d690051de654f41e589889dc725ec4bb84bf26561fbc3f389790a1a472cb5c84e707962622b5cd3b72d5e4782b1bc977097e1ff48ef91f91de658dc4c5953d13125ae44bd83d10f361ebc44b825d04b612fc32085ab0dd250dc2f88ee31e4a0f4c77356b98c824152b5bc76f24b958de3209636ad6b43d49dc563792ee477c7f687fd20aa25ec802850d12f2410c87391a51fce1ba42d583cf0c4154ee779953aa0ab25dc8ef84bf0ffa47e482a96372d6a25f297ad43512fd3b9e3888f070c4218a47738996a0ab3bcca9e83cb131158de4bb91df0ffa225cb1b8977112e1ff499a91df097e47e47f685f10d4e1ca434190850e521b7c4bf86ed12f225dc25f91f91de63fb41e589892a7a415497a832104024e9ab5ac9770ffa225c99a91df1fda415497682290e521b7c4bf5637a66a4c642d8963712e94156aaf80ff200a25e4aec967512e954eea9d90989fe3398c869557fa2b625e4acb957f104259e2b53c98b27723bd4b5351bfa37e1ecc4c55227a44e25e27ebd25f087e4702a91d1fb0462506ab25d49108e15466a8c8976acbb46fc3d293a4acbf597cb2e964aa9275974b2f9492abbb597cb2e95dca92f5974b2f9496a897597cb2e944aabab5754b2f95232cba3f5a9abd65f26ad4d26aea952326914b2ea9195d525954146aea952320a141368268ff0a6a741349a95381aa464e02820d52320813f4ea918fd2a503548c9404e21aa463882a27d523289d4566a9195d522b1413eaea904ea687548c9a14fd99fb24152a35d52328d54da6aea952326d13fbeb2f8feea6ab597c9aa534facba4d3a81dd5d5207540feb2e903ea59b59749665449acbe51227d4d65f1f514b46b2f92d0a69b548caea934ca2875754a919142ad6757545bc56b1abaa2dea7f2cfe51729)) (q (ReplayFast.packedGroup 6 0x25eabe9d7d308e150ce02597a6a37f46fc3d287a128654ade9c682b5058a4adac10d7870b56406ac0fc9770ffa4802c0ec25b12ca47b4c04897f0e1208fc4be581ba2624ff42b58f6b1ec2184430991e924b96066a1e87fd2776261c243973ea13f1ba48958321213e5dd44bb5817a7ae0fd497357d5afaa49b2b52c2592ee65a9480a581588a20c44238581384b25dcc83a9419142254e2c08c50d12ed603ebd0980d84b65062c05c7e912ed602612d941ab00f25dc3fb93acae13052cb8458058ffa25da9e4c97f296a4f24b0e5803a67a5202c00d3df130d5ffe28c96629f5702cc07c8faaaffb12dc26189750096261abfdc0f923b95fe60d78f9cafef12dc28991caafeb077c0b357f3aea6059aa38c4e7276d42ae8559470afe326441db91baafdf44d495e8e9b27b55fb64bd81a5286a5fae99792feafd350f43fd898aafcf0bf44c384bf12ed51562428e59204e092ca2a8250a8db134ca365727ae4e2602bf2c0ff06d55f8e4c990ef144a5022895d12b065625e2bf0d39913ea4f42befd7d912f95f760cd938cafb7045c0d681dca94b3a6ca5257d992ee48e49ce57afaf5e3e72bebcfb9210d5f567df958aa447488c4c557af83665ebabe9c47727855f460b081692f9f045cae85327a41a49b49fb57bf8d1a19ec34297bf124a244c491932724025d841d691870786048c99e920d24da4354768897d27ee1bf4a48899323f64232993c6852f7e248c993976127195f36bb983ad02bd4c9ebdf89250d1a4802be2d0f5276d5efebdf97c5264e5f34090951912e95f36342868b0d1a5efcbe2932724024e34bb9909caf97066ca0c57c989ce45dabe3c98b2dba4e7abe2d7bf0d161a1483589872f8a0bf44c583b712d64f0c4c984192f8e5dcc84e57c7af820f0c99e57c5af7e261c17e898b28e6420c1db906b2f8a5f040b093c31da20f0c99e57c58d0a5d82be1c3cf0c455f0617e83b71316057ca399082ac37586c4be57bfa0d60eb4a0657bdaee6065c83a57bba2565ee684f8321276d5ede9949200af6b3b440b357b399d257b467357b19c9a46f2bd7c09703b95eb64ef969aaf57264c4828843118a502285ec99312fa4a8485e9239233a435abd4c4b5096e261cbd3c3b702bd5e9639f8974af470774b7cc0a12df15e86b618620af3b0f3cbce579f88a6495285bc8ff216d5e761e69298af374314877579988a2116ca45579783ba45340af8ec71cca3e827c9cf9321dd5e560a1813d2b755e4e46094089ef7137c7bd5791a1da188abc7c19b277d5e36b4d84712f17114cb0e4fcd864211c2b8dc9770fd214d49ce566da83e4f6c215966ca8974acca254f879f0e25faa62d4c5132157ce42695f29ceb395c73a4e439c865c6a966d2cd1f9938ae9668e2a9fcb3f945d556b19fca2ea27eccfd92d615e264198837132d5e1e2de8975025a16e44bd54c7a98e25d2741cfb11d055a4623f96909c83116472054b780c652da8aec33122b93dee7bd8978ac571fdcb1555a3823a568aab1c6fd2ac554f6779953ca3b33b6c8ec54799ca251e2a61d4c313214c5698a8978aeff5dfc4bd575daeba264abbad77512f15ce6b9c8990ae7f192cb9f518da31a2602b97d72f12ed538ea71897aad1b5a344bc5699ad3225eab03d60712f557d6afa8990aaab1facaaa538787ba4e1a878d2ed21e13f5e8358fd6add75bac4c055a5aee65692bc1c9750a165e0a9e7c737279d5e164bf822d08a649eabc1c4b32f0325d42709258aeff1b9497e54d1915a5342bacccef19e25d64674577d8dee5da2bbcc97d0de25de2afbd5f712f95d7611e975caef74f6c4e893d6aef3195cb955777876e0bf4a0650f7906243da959d5eb25662622bbac50d276d44be97b95272772207489757738c9a068c4c0577193021bc4a0d576f9322225c8e0576d92ee12fcb65576592ee12d4bb2576b897e4b6abb4c99323f641fabb3c9810dfa506abb2c9770a164eb2b28d65113215d8e17e8986aec319340cd9074aebf30049ca8c02a9f353e44be50c7ae56431c9fc575d883a4232badd25f075a4702ba7c0992e9d5d6667395ed26ed5d5e68590652e8257babaac993067a091c83f575392fa562cb9e57519e1e53828eec98b080a4b9c1f283e323b94e5e1f289949f570cf47d553dfa7be284c9cb5323897e4c8aba7c975096a5372ba6cfe700da1882af7d6d32bde5d2e69d96f6a9bb02644ba84e329b95d267f380670c4556eeadd897cad5b3d8436d4f879f0e43bc87688f72d595d1e92f83ad28015d1699e9218a06702f48195743a0ca5bdc69d9741a6fa418caed8d04ae7f19341d884049e173c2c7888628ae7b25f4378923927f15cee0bc908aae7323dc3f490fcae6f138c4ba5735a472500ab99c3372e6553dea7b897cae670cbca5497319f623e72b56d4112c4a5ab283dc5b520f54a564ba812100d2012c13680992735565674e9594a31b25bc8c64e839d0606cc00f80b9285614dc94a897cae5f142c9d64ff79fee261ab54c9912d525032b6bd6d713215cb67238f9cae574fdc7ac93f8ae5325dc287939d1dbe4eb2b93c197277d5c967688ecd21195c8e3fb8976ae43262c16393a4ae3f0c548a9571d92f246948e6832524293a5ea068e9727855c6e4ba80b91c9602c44ca804520215c6685481e927e94d3e4bb898b0fea5bc29aad4471a1a4dfc69e8d0926fa) (q (ReplayFast.packedGroup 6 0x10541e783cb08d611bc84e9299131225e47f396c3274203fca0c91fb2ed2405cb9692151dc646f2737c40b13223bcc4b8898b12de25944c981c9039e104c92f8885111a55ac73783cb080a0f3c1e6846b131244d47d986e90c826084859909f295a4cfc4bf927b304e603a737c3cd039e0724c1086e91cde0f3cad24e6f881626447798971131639bc4bc832112ca1ba4bb9888d110a10540e793a13026262c19083cf08d6405ca5695ca9cdf1bacc12c3cf07960f3494c953989ce2622c0ed011134a5012779c3cd20d6102c4c88ef32382607444694cb2a7225f437481c9039e1904c1290af2d4239bac12c1cf303a0724c10864108163bccc12581d8dd25d84c0e52f99fce3dec273897525f24e6ac0ed53912fa104c20589911de63f5c0e68167078648328eac977303e5ff428c96c723f13bce779953912fa11ac374840b132207240e68415039e104c835897729921fa4bf487f10fee261c4c591d52d8e60748508e510ca241dc4bc95270a1a26248e582b7063a58cc9dd8fe72e5a54a48da4e51aa5653244c3897d306a262c32590772a4e0f1c4c450a1932225dc3fb94c9130e5fa4325898b20ea09a415f90a0aa4f25e42869527233e25fcad991b4a14354ac4c593a5214239428ead53912fa0724209981d225a0f0c906581d88162644779906b2992261c3fb898b057e5fa4374981c9de71ba420589911de625dc3fe97e90fee261c4c582bf23aa6076c0e846f274947564c582bf2a7225f423586e9081626440e481cd039e104c835912d237a42a48e991d52a5660c41e19834a3ab11bc9d25831911a221492f82bf080a0f3c1e68ff124f61904c1094ac9de71ba420589911de66074c188976ad130e640b35831881626443fb898b08de43a2779c1c91de6264c23586e9081610540e79831236a5cb44bb840b13221ff4bf487f7130e262c15f846f277560c64c886f712ee1fa43f887f73062262c90596889de754e44be846b0dd2102c4c881c9039a10540e784131de6475472b897703d6433c3fe87e90fe21fdc4c3898b306254acb44907701fe47b484683d70c8260d2b44c9790a1a549c1e58988a19f49ec8da8ff12e5a1252c18c7fd130e1fdc4c582bf0fe25fa43f491fd21c260c4867912b0a1a391cb4b91b49caf25f4a9191bca3ab54e44be86e90816264483590a923aa586492f89871cae25da779d53912fa1ba42058991039241ac77989872d12475492f89771caf5fa43fb898b057e395ca95840508de406272bc46f21c15a264be952320153bce4c887fd12ed54e6235840b132207240e6841320d654e44c39619215223e44c98ef30de247ecbb486a912fe49ec8da9689257a3fc473881771cae0f8cbb787fd12ed5dbe4c891c11fae5dbc8908167033e2654021897512ee12e428992769de7102c4c8906b2a72261cb0c88f9132623fc77986e9039a104c4bb8f250ffa47047eb888b305e5a940af816703de5f54a0d822d12fe195c87692012c3a507428c8f6d218d5866b0c8990b0773db4a0e5831931625e419093a72e5a475a737c64130420f3c314509f8c8260844558628ae475a4c4ba4e3fae5a4e9ac1bc89323a554e64bb840b13221ba4a9c81cd039211ac77998371c7e4bb439496a520d61904c19972321c2427c4c54e3fa4f61bc4c175837839a104cc1b8ff11c7e5dcc32096569c7f54e477986e90e524bb4aaf5837aa723bcc23586e9081626440e481cd082a41acc1b8e3f0e524bb437e86f11cde46d44c9897f13165a2484693db21fa3a6c90e943d242a25dc06489790a1a467ca038989225660c271fd7730c82595a737c99125da5a2499c8976b06f54e423586e908160734209906b306e1ca4737898b2e475dcc4c89723238217b4c194e6f8dd2104c2359539306e60e43944e51a2560c84bba5839857e5cfac1bce6325da1bf4b928ed91f4154e623586e903920734209941b20ea5dc437e977312fe609c93d95392cae398cb928ed91f413bce23586e9081626440e481cd082641acc0e952b1de6261cc1b9657306660e48da927b1ca238bc7f88e6f0762057c71f8047009625dc4ca89750fee144cbfb898b056216d434c869b2e7e1ca2c1cc1cd0dd254ac7798987306e41ac32b98390762057ac1cc04b12ee25d428985b50d3160ce7eb9832b06f102c374846b039210540e78413306e1bc43208728b06f60dc37e86410e5160de4c8981d306d5cb67548e9d2e5960de93d91b512fe0f343209821306e05e41e78628b06f264cbf79215213a25e2a9cc64120e93bce205899120d63bccb80976e9de7102c4c886e92a56073477981671fae1ff44bb4ef388162644b80840b13221ba4a95981d08d607240e6841320d647047eb90fd3052222c0af90a92d122404bea92bd1fe204c493d86572ee21bc49fc92011de660444bc80ff13165b7480e552baee654aac0ed809303a54e2c1ad20d2cad60ce841815eb0630adc9d2582f8e52506cbb98268b05b43f48549092b05725f48f7900b233208ec0538994b053264447c896521f9609e11f91fb12fa1c244c9509392fa54548de58258dd20724209906b21fa42a439498250dfa1bc4a488993211a25fc93d92bd07ba424c0bc83cf0c51609683590fd0826072439490a912fa402c098920d1db2523493d86f72579608e2598975009e4e6cb1982771312207c948507ba0f6) (ReplayFast.packedGroup 6 0x4c444bb898b12fa5fde4b19650aa4f1bbca93532592c24c9289ccf150c55607e4c589632aa1549e7798981081626448359527303e467c27393b7104a20744bb91390fd24bdcbfb912f03364f1abfbc97f1302245c0cd8981278e4c4497690baa2734e749e08f592d5d44be4c891c123a61fa43f892f712fe4c6e114822d263625f2ad9c7f72381607e2868976aa4f3bcc4c0840b132207340cd84e72a4e14344bb5527a33e4edc92f881d12ee3f842f797fd02bd3bce20589910392073420a84131de625944b789711326262c3749527303225e41e583c308d62624273981f1c864534ad983c324da48344bc83cb1312139c34486790a3e4274bb987132586431c8978e6322724f62ad9d26d241a25e49db919f104a44bc4bf90a12b66398c8da9813258544be4bc9779225d42864bf95b327b1390e4bc84e712ee25e4c0897fd2eea467c40e8fe0b03f0afc1ff83fb130e057cc08981eacc743d4b31558392fe1ba4a5894870c0243b484d88b32b05606620589911de625c44c5896513266064721833d064203e488b898925ce549c0e683cf08d60ffc1fa83fb27ae4f6c0af89d1048642844be5819a0d6104c0e78415039a072420589911de6549cc0c897113160c844b2899312de1ba415a83e3067245b423593d7302642a4202925f2215390e835840b1322104c0e78415039a072477995273032390c8a697f7130e25944b88e1f13160c841e695b512fa52c41e589891326114c74195ab20aa546490a80bf12ea405c021804904822652ad5c3cf229a25944c9897113161ba47f395ab29aa188cad2933f02ce48fc9ec83fb019e4b9aad5cfe70b6a16dcad58975267e010c93d824121b53a0e835840b1322104c0e78415039a0724779952730325fdc4c394b112e2262c19083cb13120f3c1e689651326114c37491d520aa3f9cad5860121363a0aad5c6230d12480282ad3a1302248028ead215041e405aadac3cb13120f3c4c9845313160c84374823d202e485411391b50c0656d43118fe709ce4e8270fc1cd2a4e102c4c88ef31c864534bfb898720d6104c0e78415039260644b289931c3e25f48ea963392fa44b44e89198ab6b1a2490057f7a0d6104c0e78415039a072420589911de6549cc0c97f7009656d4b194e1f839a549c721914d1c3e0f3c85054b1a962264270fc3cb13114286850897f0cae1bc48358413039e10540e681c908162644779952730321ba470f86991d064ff47b689772ffa146482a4e838c023a0a70fc689240142864bf86570de241ac20981cf082a07340e4840b13223bcca93981912e2262c19086e925064284a0e91db079e0f2c2fc89891d0616d470f897511fe012cad5910a9d0741ac20981cf082a07340e4840b13223bcca9398192b06261cbfb9632ab0717e44c894e129aa4f0447f90ec9c87102c4c88ef312e2262c19083c320d6104c0e78415039a0724a9398190dd248344be8e432b0646949d080fd01fe5fdc9398987017e38b4060951912fe428480886f10cae4804a0c941d264e0f2c34486130bf223fc4c494d51f45560e20589912a4e3bcc4b8898b06420f0c209920d12fa073c20a906b039a0724c0c8977211e1ba4286971b079e0f2c4c484e721ea1624adf97f7130e551cb3197d89c3f1ba4850909a9c87549c20589911de60f0c209906b039e10540e681c930321ba4a5b8975079e16d4ad28e430cf254649009477130d390e2da86990a2625dab19c3b12c66420c0af5633833e25c44c5896513260c84a5e833d06720afc92089772c665dcc374909cafef549c20589911de625c44c583b120d6104c0e78415039a0724c0c832112ca1ba407c80fd2106057c0b19773302606548b697f71c860374b4f85b521395a7e4ba90111c3a5a7a721c19512e2262c4bb80fd01f20c84b1985b512ea390c06790db1c3e0034a1557f793160afc4c9921d27760bc47ce84511c470fdc9ed516d93260f8c19c846b27b558ce0ca897113160c8437496330d32144c8b68e439c864e828b6c3cf2b4958ce374963322d960664b8898b064225944c9943d1cde0ce490e833d300a261c15f93a501fa25dc3f898191c4616d4bfb4e23930e0ec44ba8e232d26012c7f48063032a560c0b157f792ee25bc1d8897113160afc4b289930dd2144c34c916d2c66057c20297f7008e0f9489a8e83132958ce1e795a4aa1f604ca87516da7424b8472380b912fe195c4be91ef2cae604c8b65819931650f41908987057e4e944bb80fd1cde0cf419c86e901ba034c2868e230b6a1a6484e973f3032120423d96fb0cae46d2711c987076225d4b49804b1fd206540b190111c465a7a737c98b287a4eec15f89870ffa25daa93c6e90b56549c20a840b13223bcc4b2899312e2262c3748e6f2c6616ac190943d20d625dc3fe90e13062261c07f8699057e4eec90e83cd079e1904314929928323f9c35d92e112fd60c60e78415081626447798965132625c44c586e91cde58cc190943d039a1ff4289898712ea0afc9dd921d079a0f3c94c8fe700964e847259010ac6716ac4bc86e92a4f190484e4e5184625062c10c9931d72113c95e4e6f881641ac73793c121526082850c97f0de2195c9418f99283960861e69820ab97209497b580f9312427e45994d4ad8725f4906900ab043073c0e498210c821ba420589911de625c44c589651326))))) (q (q (q (ReplayFast.packedGroup 6 0x61de4bf81af249325fc05d91b49fb73f6c92d92409fb70ccc7ed55eba4ce59244be574b9fb24d4c7f2952125665dbc5e19351182630b493f935b26e22e645c88ba5177e455c6078c2926ca4d649698cc9288a413c5d08bbb20b2302c6129367268e3f146638ce119ee41349ba8fc7198a33746798d0f1fe65ac466b95db19de5d2a826d5212099449e89389fb0c515ac67ec8fe526a65dbc9599521287e2f0c9a88c13185a4d6c9b8944317322e445d28bbf22ae303c614936526b24b4c6648cdf19ee415c8278ba1177641646058c2526ce4d1c7e28cc719b633cc687937f2dee34ec9be8d0b19de335c6628fc726ea41369bd9379186a4b54a8d903b22894d4e7f29353209a5c144bf504d9fca4d4c826956f17913f967ec8fe5171e5ac4a8d897cad633f647f28b8f2d625d7e9318b98aa435484baf897aa5674acc4c395eb249226229a9cbc326a561d62db88e927513c664c5921d29793c4e7898f19243561ce0af90f32ba161c62f5939302bd3f665a78fd8b0df4104824904b164a541c9c051c5809e4714a55939ab0db25ec2d590dcac8325dc7cf92390fca47e2924d2492c8225d2c35d5cd248e02c47ce569992f6195c3729698b0d351f4c315591a93a59bcac88f9eb0cf1a8c9ce511392fe3fb433e85050a324e9c8899130b0cb33cc66b8d0f19de3fccbab5863864203a2c30d6d32689617e7a88f9eac433cbc79a9620b0bb25fc32b92f70dca44c2c2dc0ff0642439ac2cd03d003a4d02c2bcd7b21ee35f2c2ac56b12fd614e20d93c4b0a3455c82e984f979255bc5dd55ed99c233dc67c8ce72bda336ab10c97723ee5882c26d0a92789612e8fb96631f3d5c467d492d11b1e5c42c24c0c3243a3e7420d907eb08f4cac8fc5845841a4ebac21c0ff26565bc2c20d32b27595db64bb87f52ed960fe29291f6a1b33fb486c583d835a25fa97fc09f25fd3c9625a972ea4ef0f2c4c4574b9a12341483290632e9544861e183c91f413c363108f0d0c495dbe69b90ab1a6955c61d3897d2ae25742867c9811dce5062b64c9772eda12fc4bc96c92de1395eb809004b0634efc134864125da1ca294ad0a911f246eab2dce65258555569898404a2cf0774b6d901aa05f1b7c8174fbfa43a4f6ac07c3f30906113286cc50d227960ce39f9258ae6b25f44808f351e5e5cd28f3d1e72aee3e7abfbd0a924be246c9e155cb92f24edcae5919ea9ab283ca48897f304e390291fd3b71e825ae2bfec98b12ee5ff43fb96f0a273130c4bb512faee6192c9df505599ae4df467a8d08a35b1bdc8d6513ba33e4edc064913aabd357a44c05483a1561e7c20291151daa520aa6bc64b0dd21ca27c0c977079216e4bee97fd131609641d6816704b64bb42da85b70dd225d40259329130e5584b6591f924025a34339851913121e7ca9e896b132608c4116897d2faa48e49fb983b1f02535aabcc97f18ba5c14abc547192f2208ca384ef3a7e228049fd56dbadb63bcc4c0905520d6102c0e68991225e25e489c9557247e4f1c97694d512ee03fc4c597f712fe073c209983321b2264c118897d211e603cc1d96730a321a64900909b0b6a057c0b48fbf1d8e3e8473391671312207caaa580f92fa264447f93c1250b3e1490d50d9b0665b6c779898120aa41ac20581cd132244bc4bc91392aae48fc9e392ed29aa25dc07f898b2fee25fc90b89632e72436447a815f21da5ff4900941d23f25bbc28c96af2d155b6e82a8ef320d6102c0e68981132244bc4bc91392aae48fc9e3897701fe262cbfb897f0cf2195c900897d2db6057ac19d0551de641ac20581cd1302264489789792272555c91f94d512ee03fc4c597f712fe60cc4b189932dd64a142db89770d32144cc078974b06726448e098331116261ac07c5b72d26261c1e5980ea47f5354835840b039a3bcc8978979227226444c0955712ee03fc4c590552fee25fc0e78413210248fc8398963132616ac9e392ed046225f484786570d321464b398f35238e2234b2d853f252a261cb648f890e5a0f2c4c452959316420c1d8929502d6262480f88b32cf61cf49cd92b91fce399cb3583c321564b0ab2dd1f90bbe4fe28e3c97f12fa195c85b983aace708c4b39897ca16f25f47ba90b6b07725fc876983b2c3948fe89789791de6260489c840b1322555ca6a906b12ee03fc4c590552fee25fca6590fd2a1616ac9e392ed21da48fc847865712021a64b0e941d0a32471a91fcef3130244bc4bc913908162644aab906b20aa4f1c976950b299653544bb80ff13165fdc4be823113265ce491f86790a0a1464b45965b2c3948fe8e085ef27595356835840b1de644bc4bc9139130225dc07f898b20aa5fdc371897eafef26044c89311278e25f411697f713254156779819b130156ae22d91b4a2733bccbc789809f233e442f491389d07476c2299130ac631fa44bb547f9fce137ca3f9630b047476cbc5512fa25e0f2c4c45527a1ee4fb2897cef313025e3c0e68ef31302139c897897f0dca549c2058991039e41ac07f80dd2aae25dc4c5850d10465b2c2c4855f0aae066c9e3955512fa08c44c98963303e5f1c4c39823306555564bb86572fb21a64aaa97ff0b5625d4b498986a25f3bcc4c0912f132608b40cd93c6ab6b262c8398e1f8f4a4e7a897d5271de6102c8358981033644baaabc0ff2aae25da897c99123e6) (ReplayFast.packedGroup 6 0x25fc32b92ed12da26443d2851312ea146428298912c1244ac80f88191f6e14d4b9591471f1a3d548f888af2fee41ac20384092722623c2db90ed2faa50748198fdf221244349c99640afef42a44c897f72c9e11c49e889870e5a608a8f8c51312ea14642828fed00ce047c0cb96412726177c9cd943302be261c92f873127a15826b0493ed2a4b08c44be8f672a4958264c58f9f2c121f949f658ab931662344b3897313025ef44c9822d0dc625fac48c7f50ff615044c397f12152451ab04c23112fa3e7c91c9608b11b6234bde85190a0a62444c991fb3156506aa92cf6522f162ae116897f046225f432b91fb13161e9428c85053156407c3f285352a4962ae118897d31564fac8f8956d22f16236bde85190a0a1ba4371898112fe08b4c488992a3ff241c95054159eca5052a92d525254150567b39414af7b5ef44c891ff20e625bc9de51ffa3fe6234c5051b98c8a46e2bded7bd23fe62fc7238fe721ca22bcc52851312ea4b9407f9073130246cc4b48a072f0e264ca0c844f08a61144a48897f12fa441c86796a1265a4f0c75d9087315a5742972d7bd314a47fcc5f8e4723b60c8428989750a1a3fb49d393bd225e25cc8d9896f12d219cc4c9845325ca1c5c8989287244e475ca4d847523914b964c9845312fe113c7569419219e52444be96a125ca4f0c8438ebb29715486a909578a5674accbac5053969e414abb7d76f2ded4d56bb79354ac735484b1c5493a5665dbca4955ddaede5772a4bd76f292d512ea90976f289557565a792b32ede57529a4d521169e4acc9a452cb969e4b2a828cb4f20a145665a79158a6872d3c9a15047969e411a7e0d2b31f814da69599521169e4da29bbd2b326ed3fbebb78fee9f874acc7e15449aede51229a6cb4f2699450e5a7952122854dc69599370a5ab548496a5353a6a65484a1f527faa424d4c93f58d5aa42302ac69d2b319896346bb78d389fcb3f945e14fd99fb22e42c67cfe517896336a908c0eb197548460958c9a566331ac63d2b319916316bb78d3ab1875dbc69e517b9fb22e3abded1ff0dd2260407f93bc9c8f47fc7f6850d0642469407f8981314a62fc50389691326114c4bf86dd28325244867844f27423ab483996a1265a4f0c75d8e46ad43264c89b83ad2acd4e46835840b27e5391e8438e4729f162fe8ff988d31434ef489786e920ea066c134588d81fe2604374864b20ed47fec52898b23fe62347f390e5314222bc4c5899112da1fdc28c8505317e54944c9921f27225004229910910fe5a82c46d8a5131647fc4c8896d0a0a1464c48899308a625fc22787f70a2625d47f6952520de4e44a0086810d0e19dc448887f079e261c025988d2f7a4f1c8bd926d241a483abded7732f7a52b28ffc98b314262948ff98c312e6066c9e358c38a32141490f98bf1326114c4bf902f20d147fe4c598a112fa47fc4b9819b278d63066798cd730fb343cc3e513792fa101c20494f9241a39247ce51ff93161e9428c8505317e47fc4c9841d07f2507ac50d8a1130152aea559136b17f262c4b39890b17b04640938fa0b17741ac205986cb173260436e9770b1670becc5958b78dc612b425d85ab2d1e18a2c29c2f530a5593eb27932cb0ab2c34a839854b16b10641cd93c4b0bf3d94c2f51ff931647fc87b8f9f0fca42628e7c9751c96473ac59c273225162c64ca98af808605a2c48c98b0f4a624478b55c18fca407abd8cfe721ca4a62c48d01f31371f94aa858a5b14a262cc4d80ff033609a2c4dd8a513160c84c4d851312ea14347f683cf312225a4503896f08e262744c884092f623f9c37490e523665e1c2db910913265064ae0897f219e441c87686f1211a41fc7de897d1daa48747d098ada41a00640dd9422ab831b14c2494252c023b64ae157b193260c849d0984912fe1b74867941920fe1bc490e972d2f616246c4d86e90c9641d2c24c99301766122c52d89b314a628c07f840304d1629628298a5203e1f94c4d89730a326244a7f90f707f24f6ac52d8a52b8203fc0cd8268ab83626cc5289730f4a146428293eb23e24e7c78b98ab21ee3e7c3fb899320fe4f6c7dc8f671322106420d841d12fa4a0c90f902f2c56101c20492151f3a46d4a1281bd2b8162ae9f591f11eca3e7ac54ce9f1fd1629e9c991f8b14b626cc51c6e9231d6286374918ea50725fc36e9282b13f33849ae9054a5d71fd43fd92eb130d56d607f95572b69627675f8470a40725d408c899301fe262c995969521ee41fc20d8f9d00324044a0293930e62480cb2057afadb63a5cbd74f179e2e262ac4dc403278d6266362921522123f9c9d05897a1ee1fec9f65895a1ee4f6ac49ce5d1cbe49eac48c98b12ce554278bc9671e2d5806b00897ea3d30c9c8f4588faf0e04849f9588d92ea09d4093939ab11716ec2d48fa2a0ab5dbc6708cdd19f234349bf8ff32dee525c69d97b320a962269069440b10f03f407c8994afd75fac8425885a40a505aa20d4412015620e85490fcb103262c6c495a92e8544168828b82b0ff335cc3eccef2e875dbcba1587badf64232b30cfd52cc161e67ec8b4f2a424accbb78b8f174a2efc8ab8c0f1852440c820904920a62e2c5d08bbb20b2302c612937b26c23f14663897f18be541c9ba93811f8e411c662903b19ba451467992d51a1e4b247f9936d1f8633bcba1cd0b2e85)) (q (ReplayFast.packedGroup 6 0x144c4ba85190a0a3fb487391a51c4a4e9c999924f17923f9c03280b30176261c6739351210e632c9349045274a5c8493f8c1b056a30b48f7935b12fa30d49b8926722be3e649ac904725a6413cc638ba1288a2f04c2898cd1852440c9a38fc5319257b482b947b206e4d14c7b8407081249ccab48b811f6e3a6481d8f9f199a4dbca4e8cdb20b2343467998d5184a3ddc459872d212a3d749ea58f7856a02cc03294c5079249ccc72547b88a651ec2048470b1e725fc19089930786114cc4e8471081263ccc7a80fd01f20d541af98af1c47604c71158af92ea443c202917307ca451e8a390db296e62bac7ac9932ad20bcc20d833306d663a61fa93d6b1e710244bf899308a60c84a3d98f3302663a2c79c99312fe405cbfb98492faf4cdc7349424b1d303e407e899312fe25d4887918724e652dcc7457178b56260477398ef27e64e4449193c2ab632c2cb5098552b61419617996a126a63f949a898cb185a4d6c9b890412092414c7ec8ba5177e455cc668c2926ca4d6496998c7288a2e2c5d08bbb20b263546129367268e3f14c6495ed19ba33cc6878ff32702411c81d914525aa4b249b68fc32566342cba09065318a630cb8b98d12cc24ddc9a496d12d665f5c7cf513786660cb489b58ef8ce663bac78c3f7211963be33b86bb24ea63b64fd862aabfb497491793e3130e42acafe51ffa3fe25f29e8d3531fca4d44c658c2d26b64dc4c3e93d131d752747cf55fd85fa012cafe4f6992fe1bc432b856b250650747b48f5f0c2249728f7d187026e04ecc7380f923de436cc74c0bf2399639e8d293a70166436ac72c02b0052452ac71c981240a0f241e198df12fa1bc4bb397f7023205a4c70ce631cca49eac6fd2a7290163761e183c9311e443cc6e98df01f252dc0b358df87860f2419093a7016652dc0b358dd87860f248878321239a469405980bf01fa49cc0b358db809660e4c6cd17302bd635e4a89768a87f1b04a0d56f7a1b646928a3d1cd228e02fc4ca5759a6d6634270ece1d23993e369508f8d2d9d3dde6e5937b26ea3f1cc698cd719de342cba0974320ca631481c98c31f52370c6e08d8f1eee38aca9a8d8d228a4b4496a98d1259259849b69376b0c36184946544ba68e4724a255579a8323c1c8fc54b9a68e47267e298c8a20f261c67392b1220d526e3fa879f10b161964c38ce72da26192c56c19b278d5a8658690331615441e679987eb0fb2e645dd905931aa30949b3904d268e4dd4c4fcfc51f8e6324c69989ea927524c7e197b319ea61f29e8d46b2092414c88696d127a13b065d98bb102f63b028a3d14712e94b9682c98d4b14b33bcc698cd6afc3169cba48f1527e54a5e4c384bf252e5f82723d381208d5b8e2d296e2b17f49b48c34e1d92ea4f141ac840507ae45cc70e556daada3e7ab9dcbb32e762ec2c50c3e5270955b64be86f123e14f469c090472e954436572853915cd42f620e91baa8f302d4a3c57f7a57a10647d055a5a17e0bf4b2e52119f8e634a8d9c9d327ad3b060ba89949c3b03e44ba83e307ca436c0218169296e38747609164afe710649eb52979eae47e28a3c043228d597623d83f52775443e1f182b508093e6657d9380a28f05a470e9010a22710141a893da9c97012c9c9898723ee47e28e6d1cd138a4e828c3c1671346461a7edd17b174a633c9a898cb208241248298b8b17422f048ab98cd185e49fc8af936326e233a44c3897f18be541c9ac938125a6411cc63903b288a4dbca23905931aa30ac88193471f8a6324670905519ee634c6868fc726fe4dd4bb7937b318a309c9be92d51a1245146798bb119b605ec9235179b0aa2c2a8dfd14525a946e6c5e9692b03b60744ba52758c521aec9f956cdad9a26427efc99105fa5fc28f8c97d2472242c95058ab930e47e47ab93deaf7b144c4ba850d0a3214147f697bd315647c47ef80ff0642616cb4691a5274e3f9c4579275045a08c44bf897d0cae46e48df89912ce625b42b591792d363d7c7b4988f245e49749f190ab130e09dc7ed804b1c964ae28dfc23112fa08b44bf88af1fda14348d28fe70a2625d4b4692ed237e44bc31094b32226426c4858535228d46e6116897f046225f432b88af1fda14348d28fe7274e144c4ba968d25da146428291b9132259cc2b59179283a5a6c7af8f991ed217e4887922f287a59728dcc97f12fa195c4578fed0a1a46947f391b90a2625d4b468519237e44bc31094b32f0e16dc889929703360eb479a97f2a4eb3f7cc5580ff132649d44b49296a4eb264c8f88fdf3156616c7f6850d01fe0c848d28fe70a2625d493a897f23665e1c34385b70b4e4674457912f221252cc8769211130e012cad2899121d2443aad2c8af23725f728d9d1f11fbe62ac4578fed0a1a03fc19091a50a2625d48d995a5277d49d64c991f11fbe62acc2d88af1fda143407f8321234a3f9c8dc93a72f7a4bb428989750a3208a499980bb12fa49d4bc386730d0e16dcbfb9087075a066c94a90bd02cd49d607f91b32b4a49d28ffcf9f247247fa7efd1f12f7a26049028fdf140e5062889c6730a1a14642828f9f22263da47af922ea8f74e9c99980bb28f53f7e4c092050c9640528f8d8ab23e203fc3749296afef25f44c894f711f2150483751f18dd22602c46cdc3207162aec55898b311a25cc4c097bd12ce264c118897d045a) (q (ReplayFast.packedGroup 6 0x58749508f9d2066427c8548e1d244d493e4c0924f2ee6506437b86f1132625f422983f72eb9493e190898112ea0f2c1e1924f20d6102c203840931be25f432b86f121d6623ca0c861b0c1e1864afe899308a663d2afed1ff127a1b6c7b58f612bf963d64ba899331ea03f407c98af06be0fd48ea9113239a090403192b6a49f0f2c68a832107865c147f28b99164e541ca35904920a63f645d28bbf20be632c93f90671bf232544c08dcb12ea11c41e683c908a6116c10d82171792637c4c99037239a4e9c8ab897d186a533c4b28a1112d6019407c98cd24ce195c6f58d8b15f6493c617938123fe4d14673915f208e52749b1904f26e22e845dd905931aa30ac881935f25a6631ca229065183630949bd93611f8a6324ac7903b2c723f1cc6994972072451c6e05065824207728a3cdc307d2451a873d7bd0642260428989750a1a14642828fed12fe317cc7994cf12ca28444b594192ee60f0c87380f920ca101c2049567130e0afcc1c82fd00963fa49dd8e7b1d963a64c5e921502ca52dc8e65567992a317c289897513023fb428285190a1a5ef4c798a1128325dcc19083c320ca101cc6f8c3517322c9c4bf950728d641248298fd9174a633ca67896512d6439c57d897d24ce4e04823904f17422f0482f98cb30a26334617915f26b24b4cc63840b183630a4204906b01f203f41e58d150c7a362c6f590671bf2372c1e783cd08d62f24ab39037268a3a7485582bf056a0fd46738dc120724f445d98bb11d8218442fe817b02f23e94939912121163ef4396909527aa3d747cf92391052241ca324e9daf7a0f345e483cf192a317c289897528325dcc19083c331be30d460d897f17321434593950728d641248298fd9174a2bec4be92672702411c8278ba117826144c668c2922064d1c7e298c9319e417cc658c2f22be4d6496998c72bda0f2c68a85190a0a3fb44c098f3299e372c2028e9d242a5f848e68fb91d123e7c8ff92391c96241c339865d236e500cba493d91cee0934936817904a60594890957d28b2008476590db015a50a274ec97531be30d49a9916126e22e64593950728d641248298fd9174a633c8278ba11782417cc659851319a30bc8af935925a6631c6149103268e3f14c648ce126ba415c6c58fb705e63e7c9dd949d1cfa3a6474e8d0d199a4dfc66d9147207261f4bb78bb11d8263147f8804328524df40b280231a120a8c6738cf2a28f25d46e1951d07d604648a357e1879a2f241e7897531be30d462f8c1b26a645849b88b99164e25fca83946b2092414c7ec8ba5319e25f49339381208e413c5d08bc120be632cc2898cd185e457c9ac92d3318e30a488193471f8a6324670935d2bda415c6c58321242a3e748e696b32fc241449b7905931aa30949bd93751f8e634c66e987f19ce0bf402593bb1cfa52dc0b498bd00563b2c151587f879a2f241e7897f1732541ca35904920a63f645d2904f17422f04c2898cd1852533c62f8cf31a1e61fc0de93d902f22eccba493d10b6e533481c55678a2625d4203840901f225fcbde850d1fda443cab39215239a52dc8c3506592fe317c28c85051fda144c28697bd130263cca67896512d62844a0c977321ce03e419083c312ea11c41e4845308b6637c92789870a0a1464bde83211fda144c2868981192a63cc4b2896b14225064bb9897f18be533c87380f908e2114c22d897507860f24c6f924f19ce30d45cc8b272a0e51ac82490531fb22e94c6783cd17924d44c658afb12fa499c9c09047209e2e845e09851319a30bc8af935925a6631c6fc8deb20ce40dc9a280fd079634546c58dcb20ca0be48949269278a306c8698c29056a0fd46e0903927a22ecc5d8817b043249ccc7291cca0cb141428c97bd06423fb4289850d130263cc4b2896b14225064bb9897f18be533c87380f908e2114c22d897507860f24c6f924f19ce419460d81211d2e5fe40ee524f857e0bf4999d0d3278941964bf8b990a1a2c9ca83946b2092414c7ec8ba518be14642828fed0a265ef44c08c9531e6533c4b2896b14225064bb990e715f625d419083c30792637c4be92672702411c8278ba117826144c668c29186a633c1e68bc926a2632c617915f26b24b4cc638df91bd6419c2388453206e4d1422d83cf01f203f41e58d150c7a362c6e59065278a42a486990ab056a0fd46e0903927a22ecc5d88ec10c2217f40bd821902f2084c7d2804324e64734890908b22963ef4210872d00423e7484a93d528563d7429b882928cb500c41594650ba1434e9dd840529523a6c73e8ec9068e434c8135065992a144c4ba94192ee60c84bde83c30792637c61a8b990a1a2c9ca83946b2092414c7ec8ba5319e0f345e49351319649fc8b0937115f625f49339381208e413c5d08bc130a26334617915f26b24b4cc638c2922064d1c7e298c919c24d741e58d152bda415c6fc906708e2114c81b934508b60f3c6c58dcb1fda50f4179908706b24854b598405239a41449b7905931aa30949bd93751f8e634c66e8cf31a1e61fc08c801920ca06f4a15853723f24fe4261926d02c9419628989750232499c5cc850d164e146428286730cba5d240bc8bb1284641949368b82b0ff0f24890951d1d9640e4666987ea1cf5ef41e58d1506420f0c6c58deb17321434593950728d641248298fd9174a633c8338df9192a) (ReplayFast.packedGroup 6 0x3f1cc6498d319c233749ae8cf92e2d5fee9619893266763840b256e9af7a0f345e48b9913260f0c1e4958f22f62e94c679351319649fc1e58d15079e26049028df91bd2419c94693451b9644fc81c91410dd2362c4c88c950a1a2c9c28989750a3214147f6898719ce1ff484f96e90de25c144be8c37177e455cc668c2f22be4d8c9b8933318ba4d6496998c7288a6154824905317162e845dd905931aa30ac88193471f8a6324c3298d31f8e548460d96db0d1204840ee94ad034e3ef48905855a8d62c2cc2a8f9f221a2bec8205333879a2f245cc832113260f0c1e4958f22f62e94c67935131965c145df9157319a30bc93f86f1186e457c9b193710de61bd46738987079e45046c58b272a0e114c362946b08e24424824981909aa13748298c1b25622e2c61494431742440c5dd935f20b24b4cc6a98c7184a4ccab74c991079a427c5e4917b174a633c9a898cb24fe0f2c68a899322821ba46c5832112fe317ca83845328d611c480b904920d660648298c1b171630b45d0935b178261449b898cd18524d949ac92d3318e5114748897d186a52c4881944b2cde3e8c84d96e89d23264c4bf8453079a0f3cad29893036a49ec99b81791cd63a448848fe72809427e2db909eb10f264c4bf84532b4a624c0da815f236a49ec0218049017e02cc0b98994ab4b0f24ad28992a09b325462e935312fe5c147f28b992b1e45ec5d28bbf20be632c616935b26e2339c5dd905d319a30a49b2935925a6631ca22905931aa30949b393471f8a6324c3298d31f8e548461b8657209943aebde83c906422604873899112ca264c1e186e912e2144c4ba8fed28325dcc88790eb057e60e402592c307ca45ccc438165303a04cc03280632ff652da875cfed0a26141428c850d2f7a260464a90e7132225c44b289931bf237a4833928d268a1ba4a0c8e532ee6443c324863d07960f3c19083c31b162c9c4ba89870ffa43ac81186572b06306c9c38f8d29e614a4297981b1ed25a1c7af91cd1fce49729c3cc95079a2f245cc83c92b1e45ec5d298cf26a2632cb828bbf22ae6334617927f18ba4d6c9b88ce718524d949ac92d3318e51141e58d15228226049c3904d20926354829959aab075b6c346958308e1413693389870ffa339cb8289810c9218f45cc8c95184a4d9c9a38fc531926194af698d320ae3f1c9ba904d208e63ac5868b0b30aa15a42b28f9f24724ac4480928919b61ae46798d0f26fe57bc9be8d092cde541425785c929c24f7a811cc95079a2f245cc83c92b1e45ec5d298cf26a2632cb828bbf22ae6334617927f18ba4d6c9b88ce72ee6443c1e58d15228226044ba897d186e48348af935925a6631ca2293872092414c5c58ba117764164c6a8c2b22064d1c7e298c930ca634c7e39521183604840b35387879248344c39773079a25d4a35944f161a2c2cc2a9341207a61642b480b7018215947cf801122424b0c89a8fb725124e1c1629023244e0a44122938528a2180c0bf50eb9322261c3fe8ce7079a2f245cc832113260f0c1e4958f22f62e94c67935131965c145df9157319a30bc93f83cb079e37e46f49067251a4d148a086e912ea541c229946b08e24124835981920a6306c5c58c2917424d945dd936320b24dc4c6a8c2526ce4d7c96998c7288a4ccc32b90eb2962623c307861921363874a79876d12825ab492e4e1daee648340b353339326114c1e58d150792563c1e68bc9173225f461b823d26f64d847e298c930ca634c7e396392076411c57d8fd330b25696890842b2579394ebb9910f079634541e68bc907920c841e191411b162c9c4ba897f18be541c22984713032306cc5382bf3072012c96183e522e6621c0b2981d0266398c73294b731ce394c93d58a79732563c8bd8ba5319e4d44c658c2d28d641248298b8b17422f04c2898cd18524d949ac92d3318e49fc9ad9371130e339ca22908b17764164c6a8c2526ce4d1c7e298c930ca634c7e3937526f6413461b904724ce63aa845cbb31762183c0bc909f211549060ab81192585621e00c800f002a621c920522792ea4d0481e8011002e26527c6c97f254253cc7c6890f307616dc9f957179f8633d495998ef9a1e63bac2cd85912e96366c6c8404a9e725f4a798f9eb1d72bec9c05865930e57b46e5913f2072337482a986531d5636ebb998daa1cf260437490e6b1df3fccba1524f94225062873c98121ce1904a0c924f12fe433cc77840b079a5c5ac77c9810de228444c992051c915d8ebb1844ca49f0c844c0850d1fda48145088993116a114cbd88471239a1024c2450e79302144c4ba851921ce493cbb981993026506437b8ee70de2264c4be83c31c92102c203840931de4834a7c93912d8e448c0259393130e47d48fc4e4992fa0f0cc0a844d0792421c9068e4929f1493e7f685130a0a146428697bd21ce493c4c089750786489c835840b080e637c4be86570de24374c4794190c1e4ff4a0e8f6d1f3e48e486392a124da3d2cc538168a44f0c841e1924f130225d423883c923b6637c4be86570de2521c94194190c1e489c4b2896b23fe3ee4c0d856b130e4e9c15f82fd2b4a03e4999522792fa1bc432b847112ea264cc0a9227130e606c70e956d24720be4b0e92a1213e6132913d83905fa56942398971278938764c9897d25061bc432b897530363e7cab692391f6e)))) (q (q (ReplayFast.packedGroup 6 0x5f5ebeb897eafe70f0c4c5896b0792264c4bf845312e22644bfb950718be0f2c68a958f079a2f246fc9067251a37ac9a298571b122c9cbf983f72eba42344be8c350836499cbed84092faf4854beb55f58a1a2c9c4bf950728d64124829898121ce262c4b5899308a6317cbde83cd17920f0c1e48df920ce4a344b88deb268a5b4c4c885190a0a615c6c48c950a2625d47f694192ee6637c4be92672fe65fecb9f90ab05820acc7cc9819183657d46749693023262f4bfb84192a06090c12092272502411cba58ec1050e05049c455f5932625d414b98b52bea62f2c5ad69312e93e664ba804b13220f0c1e498df1326114c4c58fed08e24cec89583151f3243dc9f697e90a8262d49e298bd2152059493694029f33264c4ba93db27ae090c1208419083662f47ce8165296e5a7abfdc975009625fc1fa83e307ca45cc89a97fb02ca090c0998e6721b66072bf9cc5f079a2f245cc83c30792563c8bd8ba5319e4d44c65897f164e541ca35904920a62e2c5d08bc130a263346178975131625c44c898df186a457c9ac92d3318e25f4933927f26b64dc44b58993079634546fc9067251a37ac9a298571b12261c67387f5288a5fccc0c8c1b1852440c9a38fc531926194c698fc726ea4dec61298d520b24dbc81d8f99208d5fce4c589870f3e264c22983cb1a2a0f0c1e4958f079a2f24c2b8d8908e244ac9f690f72fb6448489a97f2afb72e648bd8ba5319e4d44c65927f28d641248298b8b17422f04c2898cd185e4d6c9b8915f26b24b4cc638ce7288a6164940904720764dbc82c98d51856440c9a38fc531926194c698fc726ea4dec61297db18354f9e4ba83c30792637c4be926715f64102772c9870f3e4e647ab8ee51f3e407cb4393e713f64f4a873d0e713021ba4875864120e943ae289897521ce260437490eb31e61bf4c7a897ca117264461b8bc91732563c8bd8ba5319e4d44c65850d164e51ac824905317162e845e09851319a30bc8af935925a6631c93f916126e225f490685190a0a533c4c38ce70ffa427ca5a908b288a2eec82c98d51856440caf890392d625ce487e8e531f3e251c4a69293034a54dc9f956b18a1a2c9ca35904920a62f2428c85050d1a1a1c60d953328964ac4a4e96b11f3e411c88698ea9ca726443fe90fd2152402ac7ac3c307925d84c6f58f393021ba4873941aa1d72604bde86e921ce0c8428989750a1a3fb44c990eb31e64814c7a8e5312fe1bc44be90230fee41d4bb098db221e261c84f943f23b65a6c35f9213311e5df4846975502be0d541f280432ded50fe4c3879f2f7a443c1e183c9241a25fc190851312ea14347f6943f01fa03e41af92c3080a636408c83e52726010ca6c90db132a43b48e68e2d1c5e0304a479422a87f25fc1e7851312ea143428c85051fda46949d3943f2d565e1c343860f30e243f4a0991f90ad63d647cf56ab9fce0f3cba4914f21da0464c3894d8a87f19cc35d9748a0472604c798e5312fe1bc46fc97bd20ce4a347f685130a0a146428690e70dd263d46f4934513262c9c6c5907512fe0f0c4c0897531b6408a729cfed0a1a260487383cd0dd263cc4c983cf0642114c238906b1ca650fc36297732a565aac8844e53af7a0c844c9845308e241ac7f685130a1a260487386e931e663d490290eb12ea394c3fb976121fa443cc6e98870d3a25f2729cdf92f7a419c9468fed0a26141428c850d1302325487386e931e663d46f4934521d6264c1908e5320ee5ba491b93a6b1eb48144c983c3079263d44ba58f393021ba4873941a9c9304cc0b2543f93025ef437490e70a2625d42868fed287e6372875d7bd1326260437483c30792439c28989750a1a3fb44c890eb240a63d6c7a897f0de23b9c4be8e4931be11acc7858f593260f0c1e4832112ea114c23897f708120464bb098f531e543ae4c086e92836439e4c083212f7a439c4c8896513261ba487583c312e2144c2868fed079e0f341e497b1239a16ac32094192af249d415f8975009649048e75275b02a41acc0c80c324ea25fa8e7c975239e4e6c13993df9f3a487417893baaaf326043209419240a16ac3148f21130e12fc44b87fd213e55e48fc93df0be23b943538f0b24da3e3ca5685cf0e16518438750eb930243ac389920517325ef419090e7132225944c983c31bf237a4833928d268a372c89f9039228225c46c58c950a1a2c9c28989750a3214147f683cd07920f2c5e4958f1a2a5ba415f804b15f645b4378970530aa25f461b9049241a414c5c58ba131323a4423584511c42306ca55c121229938868bd8ba5319e4d44c658bbf22ae6334617927f22be4d8c9b88bbb20b26354615910326be4b4cc638c5d268e3f14c648ce126ba25d4a908fc731a6337482a8cf9293a5c5c7cf936d1f6e443496492d5228a40ec82393811c422c2cb5096b305ee52aa9c3d17308093a461e183c9241a25d402595a502324532c4cc97500960f341e789930642114c36290172b4a4424c4c81191fce09cc9cd516d879a2f245cc832113260f0c1e4958f22f62e94c679351319649fc8a08d8b12fe317ca83845328d611c480b97fb209260648b68e9107ee06540cf9053183625f461a93db171630b49339161067a2e848af9371244e2f04c28935922b24b2cc6692d320b24b5461498c731aa4b24613910326da4dec9a393751f8a) (q (ReplayFast.packedGroup 6 0x25944b895f50e2e1c747f6850d064203fc8d286e92f7a066cc5383cf2f625ef4afa819b0642264c1e180ff1322438428989751fda14348d280651fce616c71285190a0a0f3c1e4862122125e1c339868729de261c15f804b23ba392496154ef8b6e0f240cd8993078626449d394ef31434f0485498a121ce44044be58a1932608b42299017211a11c490a83f51d1a4e92a77d7870336245444194ef264e4cfc4bf8165045a010cc5098e6a7c35ef4afa83c91fda143419080ff234a144c4ba86e9274e066caaf83c31caa629ca5b9187079e5ec2ac8cfbd317a05aac53c2b5221e10144c98e7d12d64b9aafac505130257d4c5395911316497c1d689910fee5004aa19474ab23262c4b883ad1321629e6fc9067314e40dcbde89812bea0eb46f4934513221ba4ac889930642497c64a8dcb0a3214141d883990746261c3fe909f1ffe4704a0094b52d360f2c47b83cf079a0f0c8908d151f3e3ecca0d907523da3e8c90287010e062534320864912fe317c3b6950727c2422c3088d8b203e4972ac8d8a7132657d44c08965075a2642c53c32113021ba4c5395912bea0eb4a2783b1130d513e4c8925f0ffa427c8e08fd7280252d433b847112a2608aac8d8a7130257d44b283ad1321629e4c097bd0dd20c8483395f51bf24a341d698a71bd24d14b6989812bea0eb44c883c324be32542868b270a32141428983b107320e8cac7898719ce3e848bd87fd213e3eccc2c91c11fae5004ac8944f0d1a1a1c1e584712092306c1e783cd1a2a114c82993531792506c83a897f18ba2e2ca489307291219043249705174e30dc7c58b991fca2efc8b08ba126a2455c9b8952131966334a218fc7185a30a4c69915f2206335c9ac934719de4b4c7e298c7319257b466d8cf326a9629e4c098a72bea0eb44c8871312e257d41d183b113220f0c4c086e9079e0f34abc96e8b14f2604bde95f5075a26444b88d8b1bf2419c9468de9268a0c841e191410dd232542868b270a2625d428c85051fda50643208b9907620e641d1958f317a261c7d087fd30b2513c824905317162e84c53910b2b06306c4c08641079a0f2c5e48d152099560e7f696db2b0625f40d381dca2170c841e183a307323e84c5e925f08a60fcc88590a9211a4f5c121820b048208141078339239a52dc86d800f2845629e32089711b160c841e1914112fe317ca838453079a0f2c2388bc91a2a606460d98a6b1c72524b0e50e7932225fc32b94b1120260ec7cf55f593021ba4afa5281a502262aafad5f521ce638c4c55405a1ee5a52c76d8ed0c51638e4c085190a0a144c1e783cd07920f2c1e197b1253213742d5864120ea5064314896b12e226444c9920512ea3fb4c71897f08a65fdc08c817924f639b4c0e9013130e1fd4a0258e393223b9c35d9391278550164c389931e4248144ba8fed12fe114cbfb811902f249ec0da8e6d12fa501437d87311dca51baafac9810dd257d2ae0c98b21865544ae093eaabeb144c4ba898121ce57d4867898b28364814bde97610a3214147f683cf079a0f24c7189910fee53fcaa890f713263c74bfd977112fa057c8b981192cd95fee4c983c3079225fc22997fb27b53c764c090e7131614144c887f729fe41d4324941b1e3a261c3cf909f2a7a51d480e94012c32220c34395332f1212bc8fc58e387860f244c098df12fa5d9ca4898e31325433e4c5804b2726261c3cf934ea5031fd4b4a556fb1aa416482d8bc92ade4512afad7bd1302439c4c5896b132637e4833928d12e237ac9a289910a321414c2b8d890a1a2c9c2898975079e0f241e583c32bea4a04867941927ce5dcc31e86490096637c4be96cf0cae5cfc7cc989708d64f0ac4bd73f215625d44c589712ee625acc4b906b311e62d2c4bc4712256625a7ccd0a908324c9cc5e914ab12f262c9eb98972789433e1e183c9132226043898ee7219e11ac9e153e799ce32541e68bc917320f0c1e4958f22f62e94c67935131965c145df9157319a30bc93f8c5d26b64dc41e58d15132225d4a0c977331be25f461a865722be4f9c9ac904925a6414cc638b8b288a2e845dd905931aa30ac88193471f8a6324c3298d31f8e548460d96db230e4f0c8549326a50357d4bde83c307960f241e7898121ce262c4b8899112d6264c28989750a1a14642828fed08a6433cbb987130c7a192494098df12fa195cb67973f21560b041598f9920d6623cc5a56cf92fa195c2898975009614642828fed22e644d40b2926d1cce5de4b6790c7303a459480f85290a5e3f9c13b968727c5433e4c09419219e4814378908d12fa0fdcc6f52819316261c3fa879f130225ac4c984532a0e0f34b8283cb1a2a0f0c1e4958f179237e4833928d12e237ac9a2899117322c9c4ba977331be25f461a926725024d0481e96b330b2004489091352fee4b0caf3841904860904107846f27ae4e8473c90daabcf264c229898b08e24cec895831527da43dcaf38f9ca50332548bd8ba5319e4d44c658bbf22ae6334617927f28d641248298b8b17422eec82c98d518564d949b1937119ce440c9af92d3318e51144c598571b124a04823903b228a4b54613937b26c23f14c64986531a63f1c9b98afb228557d6bde83c307922604873898b12e226444b58993192a144c4ba850d0a3214147f6897f08a657d490297f702325fcc02598e12299) (ReplayFast.packedGroup 6 0x3ef4888573dae7a5d4c7dd926cae4b144c4ba9187278e25f4378865713161464282986b2e4a3acc75c8119026a4c9c8dc93292ef242a44c3901f280a41fabaed8e1278e0eb44c9968d1316144c4ba841d2eba1904b30902f317625c49e15661abea144c4ba968d075a5d742d5898b132610749f098e10a3214144c9841d278e262cb30844f2e164f0c4b894ff219e43dca0f917302d60f24906570ba0d65b6c203920d2e1559869e3899330d65984098900f27215d768c3813d026244828d4d8e12bea4f1c1d689931d8203ec07b97c10a2625d4229986b235225f432b86f12eba62ec238575d9d723acc4c991871cc639949938227215202fc84683e324e546a6afa97c1278e0eb44c9845330d63ae475988b531c23b0407d968d1316144c4ba850d0a3214147f6841d23525d740da98df27c25ec4b3093a1081262ec73a58e1a78e0eb44c9851312ea25fc229986b31c2461c1e686410b56264c4bf84532f8222d4314817924f64a4c9c884709d835a34bde95f51d821b8cb45826925da57cab45d5f52f823b04b4697bd2d1644044be86570dc63fb428691a51316146428293bf075a639c7c0989127222064b3997d2b1cf1b8c1e797b0b123262c28c85052bee58243fb9890abef144c4ba90ab0f3e10141e7898722e65ec4b49568b84d257d2760cec12bea25fcbde968d2d1609a497695f39326262c28989750a3214149df83ad12d65704901983121565fa4b159329080a57cc20381191fe95a2e1168268af8357d40cd97c0a56b109417a91bab03306dc7ce57c1af821b8cc0c97c122565a344c597bd2bea144c28c85051fda25fc37492b5045a264cb4595f6a7935fa42a0929525414ad6be086e9278d6066be08ec18dd24efabe0d5f503365f02c40d8c91f8e336cc698cf319ae343cc40586b93260f241e197f69c63338467b8cdd19e6343c82b90552e8633fc6778e3130d6335abd7c41b1d2a4f12c54c98705ea62a48dd53e1afd21fdc8dd5203a406262abe0d12b2d1a262cbde95f50a3214142898fed2f824f84bd789932d1657da772d227292557de895898b21864a044c380d101b657dab6acfa925a25b52afbc46f08da0eac19283152256262c4ba93c727863a5cb1592ed21523e749f690ab080a3b248908019303a397472f93d9285607c44be86570a6e4a82907c3ab2372461c76893c2af5f4f84895968d2bea1464282980f130e0eacbd7580f93161fd43cf9609278d5ebebde846f07860f249f097c101b657d418a832522565a3428989750a3214147f697af0b56603ab45c9632d154fcea128e692369603e4c58975278e58ac9768231045a58244be897f21561e7c32b8405130e603c241913505ea4f0c7ce9673238e0064474981d02364fcabd7c98b20d258acb0490ab0f3e10144c39601809643529f0d12b2d1a262c28c850527c2264c4b5954b08de58aa901c96b2aa14f86b46898b2bea5f04237962b08da0f0c1e483cd079e0eb412d80d101b60c9c19283152256144c4ba85190a0a3fb49f097f70232480c2d58641253218a426e96010c0217d4b30897d236e1bc4817897127863a5cbd790a91f3a437490792a12bee00642ef85291efa60747725661931610748d493c321ee25c4a7f520392ea0464b4998df130e25f43cf9202af835f049df5493a2f62e94c6790412092414c5c58ba11782417cc658c2d22be6144c668c2922064d7c96998c722b24b2c82d98d5184a4dec9b08fc53192338467b93751f8e634c66e8cf31a1e4dfcc61935326c64dc4a22905725aa4b249b694931f864acc685937d318a3ea46c78e2b1b1a4b44c68966126ee4d246678ccd05163b02c50c3c919d2261c890951d2a0640e466b988199de6202be0d68d2f7a5f04afa585ba1561012ae0c98b12d65702be0c51312ea146428293e1132609a41d6898b225611bcb15960921561e7c2028987301e45cc24197c1278625c4c1853e1931644ac4b5954b08de58aab46d68d2bea03fcbc7568dabea0c8407f968d132243849f08fed0a1a46943748fe730b64e9c28c85050336628492f8fd70762470423889870d0e19dc474969b079e1884c0c8993256a5b149e45819a202114cc0c58a1abea066cc5095f5064203fc9f0968d132243840cd98e7250a0f0c2898975079e0f2495a920d254e059a95ad5f5064203fcb46899121c24f847f6850d234a144c4ba86e912fa60a447c86870cee23a4b4d97490dfa4ad4928528593221ba4880897d0dfa3ffcc1488f920d619dc47492852f19639eafa83212f7a066c1e180ff2d1a264487093e11fda14348d2851312ea1ba47f3985b274e14642828993221e44041e783c931ce25fcc0c862129661a1ca65909ab03325f44bf86570e2a53cc2b592831d065074b4d84710c1e60649f958e7932603fc190845308e2639c8359882b1cf264c0cd93a7234a08b4059908d296e0f948b981650086639ab46d7bd2bea0eb49f08fed0a1a0c8407f91a50a2625d437493a72d1a1464282819b04d24bb472a83c9078662848c398df296e25f415a8405079e3b3473e90d523725f949739393130e0bcc17c9641242a3da439458a1a7c257d407f86e930614f86afa93e1075a26444b2897124be1c5c38e86e90762261c4c895f530b6427c0cd8993064203fc8708fed0a1a46947f393a70a3214141e786210d0e62829f0d3e11322))) (q (ReplayFast.packedGroup 6 0x264c1188c3512fa08b462e9673293a4bb41938d15062a0c94af5912b20ce4a344c587f730ae36244ba96092a4a42ac3cf94ff130e33a41e689711bf22f2464b93bf268a5c1406896d31fca2bec585935120824e04c659049208e49fc829904f22c23f645d39371177e455cc668c2f22be4d6496998c7288a4e1c2d591c724c63eec474888d2cf640ec13b8ba317764164c6a8c2b22064d1c7e298c920aa634c7e3937526f6309c96a934d30b2012c1d89482a70f5a4c1d893869d83141428c968d2f822644c0f974913161fdc9e3897129fe429487b898708da63864c893c712e21b744c987f70a2625d49ed907f07ae42a490994010d0e23a492f83cf079a0f24b008641110a52b2ba4d68d2f82146428295f5033625fc4c8981f1326114c116898b0fee09a49e3897129fe43dc9ed907f07ba484c8358471224203449f957c1abea066cbe0565592d65952755ceab19fd5f061d697c108d65d24c7085052f7a5a3476095f51316146490183ad2f8208448ed980f303e4bb407b85132c564f0c1e183c9317e261c8b8897d0cae47fc7dc881928a6462c73b985aa2e325d40f981e103e245c2c5fd7bd2bea480cb46898b0a32141476098e12c560f241e690c3075a0f0c976980f2f82476cc0f93c321525024a0697490dc6144c4ba879f250262fc80f98df084616ac25f8fa1308e3ecc7ab9297052e10144619511271e1cb43b257c18a0a1464b4692032e9257d4be098e108e241ac20396db25da144c4ba83c32dc662ec86e98df2f0e62fcb498986adc757d4be085050a325a3476092032e921b8cc70847120d60f0cb6d83cd079e1024203851312ea25f4c6f85ab2dc64e4433190e5130e25f4c6f898b241a012c8b8816b03e25b1cc5e93e123f23ef42f585ef0c4252b4b3d877d0efe462a872c97d31be262c86187f50f3e4a0425f901f308e5b1c94b917192fa4834025816b2332108cc5e5297897e62ac94b938f0efe45c2ba4d7bd2bea419cc0790370a0a1464b469203303e262c86198e125da144c4ba8fed12fe317ca838229045625f41d69749041a0824101845908b62ec4235962b2786503474b90e5215219c48ff92a1103214dc1e492812316261c85582fb080a3e748f4d70d2d454396afa8ec131c2096c64b8c350a1a2c9ca35904920a63f6457d897d24ce4e04823904f174e633c5df905f31965f047f693a121ca2f248ab98cd185e457c9ac92d3318e49fc8b093710a2625d40318fe723d2345428285192f7a5a344c59203075a607c6f592ed01f603dc6e5962b2786503474b90a91bf24d141e783c9317e261c67482fb248e483ca228f9d19be16ac93196b319ee188481d934d20ae2e8c96a8bbb20b263546158c2722064dec9a393751f8a3f1cc6498d319b633cc68798a1003250ac29b91f90bb6500aba4c5050a325ef4b468ec12bea262c90198e112fe08a44be83ad24ce30d4115950718be419cc079037303e37ac12d8c9725da2bec07d80f72f82615c6c48dcb0a1a2c9c28989751fda5d243418671183647fc6fc83c3313a0f2c2388fb9293a20649a298bf079a3454204898719d22f248dc92632792462c855985108094f269e4897cb0a325d44c3804b19d22c9ca83946b2092414c7ec9381208e413c5d398cf079a2f249a898cb185a457c9ac92d3318e40ec5d18bc130a263346149103268e3f14c648ce119ee34349bf935322c24dc4a2294471b120fd4c5492151f3a4e84b59806322b2491c82c8cdb31aa33cc6128d0926f64df49ba98c51f8e5dbcc6990393142370c08c83e9296e05aaba4c50d164e25fca8395f51d822becc70822912fa499c61a822b18be5ef4833980f206e141428c968d2406607c6f5825b192e4bb407d80f72f82262cc2b8d890a2625d47f684712db6101c2048c1b317e261c6748df907860f2c9a283cd1a2a2f248dc85ab2722197462f8c35164e25fca83946b2092414c7ec8afb12fa499c9c09047209e2e9c931903b17462f04c2898cd1852440c9a38fc531924d4c8b0937119d2633c1e68bc926a2632c616915f26b24b4cc639445130e607c4c58dcb12ea5d246e0840520720acc913915920b26354612937b26ea3f1cc6995dd293a3e7c91c9641120e177ca015749930e012c1e7897f07ea62a490a93a127b25d247f8817902d644840158ecb222946e66e589751732461c8dc958f1d9a10141598ee4b17f25f44c590c30fea4a0440c901f078648e4483946f317e500a901c993301f57d4c70822d12fe5a34bde85190a0a1b8cc0783ad2b8311dc23e898b080a11ac9f090ab2786582440c9672b01f0eb4afa98e1045a25fc371823112fa195c760825b25da5f04b46898b0a2625d428c850508e2101cc5d9391230e5e1c2db96932faa261cb95901f301d607e4c587f7303d6386c70968d13165ef428989750a3214149e3896b2b82480c855879f0fee58ac4c3840907561ba49f0840531523b241e1846b2372448432097d70dee50dac70d3c70dd24f1c4c997c12d1a262c28685191fda0eb4c70975d12fa195c37891a90c82639cc5d902f274225c49e1847121523a0c950856b247146a6afa97bd278e6384bae897d0de2195c8d483ad13265f04b46898b0a2625d428685191fda461cb92844f290e3a0c30085f92e7a20642b58f671ed647a49d092811fce57dc9f590e5130e48bc38e91b90c2e) (q (ReplayFast.packedGroup 6 0x435287fd2c3056649ca8d9c993226a46cc87f5603ad5250349e198c52c054d5e271873b24b14da69b497589fdf418c7f78d8f26ae5136bac944d20c1580eb018404b0df33a44c38dcb12fe541c62f8c1d1b1261bc81c8dc31b8254741f496071cc2524ac63d5df27b56316855835b273d50ee2818fc4a8e751cca1d534f9f62577ab1bc4bf2c6e4d3a9a8d8931d8640fa82fd31f12ed6346b1e8986a07f44d481f8fa0aa7754ecc03503f872e10127f7cfef207d5126a24903ea0c34184c6858cfb19e417a7f2cfe526a140eec6793509fb33f645d3504f9fb22e928bdd17b1749411e823904ea6874d0c81d5063a0c663127e5cfcb318d3f267e498c8a0bf417cc655351a6a2632a82ed05d3199455e8ab98cca097412c829546992f240cc9d35453a8a62602c5fd8bf1301390e3748e42af1b41acbc64f879f0e264aa62c0c3298947168e28974b05f60bc9de5665b03a599292dd25b12f13b7637e8edca27744ec4bc566dacda264ac2dd85b12f962a6c548990a3e33cd48f857ebafd625ea7c8c5e31f21598e7979662a8ab3a6ca2a57efafde264a8d6c96923596206c408976a16f4bf44bd53c992d64f22907d20f12ed3fce7f9897aa48b49144bd52b5a56a2642b5dd6bb12f162b6c568980a17b42f44c8568d85765a32bdec6df2f79588679b9620b147628c4c05875b0ea25eabffc7ef2ffd3dbe7b790b6af9b1904be657a989665ea2bc7d78f130145bebc3916ea1f741ac87d4f7d9efa51a28b5d16b12f947368e68978b0e35dccc38564fac9e2642bbdd77b13253eae1218faa9de73bcc4bd5809a40a6022c60d78f130157364c38ce92b9a630292dd25b2ad138c64bd811d013e103c89e54a3a93a528a755cd7b2e6635f2a4bd4971d5638c2c40c7f727593f164bb91cb275a1fb491c58d599ee57b4674505ba0b66352c61c799132d3e4e4c988f91f265a027e3d4cd1f463f1c81c537fa6fe630a969d2d3318d547e4bd92192cae4e5499354a3a946547ac77ccef31dd61be62f897f30de414c7ec8ba5319e4d44c65927f22c24dc46748b8b17422f048ab98cd185e457c9ac92d3318e51146149103268e3f14c648ce119ee415ca839381130e262cad48d89208e61e481d8bb331022ec2c39d0f330e657449535437824250cab08c97d241a58447d04ee58a723e7a723cbc92a4258e4a838e46aedf3ed4a23cae515ce44342938f9eb0a342b42668626a7931bf439451b9907a20ec4cb8f211e4562862f593aca79b4f344ba4fd395f63f4a907c529273951a68359468ae23116490655db8c965952c69d8d3318d40b64bd85ab275151a67a294692059558e3208a052ee625ec83d93a912ea5e1cbdb97cc9dbb048c08b922112fa481476e927b2d46558a7f9c117035a406a82bd0571fe6576c686536b8ffa4002752d0551d4a33faa7dc9910ffa53eac44c97d24f64cdc76c9888ae833f0c9598cf51a163414ba0936b318a6344b8850e59fce44ac2bd91a49d0b5e1c7bd8620b05b628c4c0539192fe06949c8906b082a60b474290dca72325fc904932f029e510486e559dab3a264286ed2051f3a5e6499b54a38a62528ac5dc819103e3e7ab71c87f1112622ca56565393221fa4b2958d3a6b24b4a7e3d66f20a94166354897ca0933f949a898cb185a4d4c8af936326e245eca35904920a62e2c5d38bbf22ae63346149103268e3f14c648ce126ba2e845dd905931aa30949bd93751f8e634c66e905519f25c5c9b692c925aa451481d904727022b94573853b0a7a5412ad8cfb5266d524e81a9492ab83411cae04ea39d463aa49d35079930241e45079416ac4f589cad852f5a5ea25f29c7c7e5257d62060ba817b248e620294bc45b1f39611e5c197d517013b6e8249052aac7558c76d920caba7222cae9501f9d924cf2a41d4831321616e091933d241a10ac805545392f650bc9109171940a506ac5fc97b285e50d4910897f0dbe4052c07c9ed23f1391e723903ab1034dbc82c98d5184a4dec9b096391f8a6202901c1791f4145ae8b589cf2331520e47c9618ab23181c5d858e1abc23ec4c2b58218c825062758ceb13041542e4bf823d30315f064c8841d2f825202b64c1312579570681d91bf259161b6829904920962c9caf29380a6fb4df4c625387a08e40eaafad5f507962622b5dc0ff2d75582617d8986af7b1904b2a4ec1a7863a348dd567b930225acbb357c1880e4f0ab46c98b21560ae484c97498fea261ac52cfc71a1e6294ba1581992fe606499b55f5abea066cba495f50a0a1464b4697c11322607c4c9967b046225f44c59673103208b49768ec10fee5ef428989750dc65824855879f130e4e1c8e388e930da5b6c23883b12b8159ee28285192d1a5f04ba495f50a2625d4b3d85ab0a32262c28289910fee4f1c4b894ff21ee607c4c9851312ea59ecb64950b0c82261cc70844f079a262c4c88971205e56444be5127a1da449aac8c98b132225c436e851312ea433c1d883cf079252b49069590acf7262c4c887f7278e25c4a7f90f7303e264c867967b205e25f487995a5089e3af409e920d317a0e8c0af567b93261c54b3d91db08a6113ca41897d0cae4a0c7b394f2a90743cc9548ebd02a64a9ab3dc99327b641fc8b990a92da75d1c0af4ec1abea066c28285192d1a5f044c897491bd257d4bde850d164e144c76086e3303e) (ReplayFast.packedGroup 6 0x3fca9a7c97b12ee3904c5687f720d6102c909965112fe264c229841513020f2c4c4934f283648c65029416a69f264c4bd92052ed261dcaef921d29fd62b64bb8e410fee25ecc56819b269e58d44ba923107962624271933901fe5934a7f939f2b0e42ac4c383b1080a0f241e18e5f1fda4c7c9d6939321a9397e4ba897b285e44f472f9787267a44d476689932a625a128bad60f0c464354bc393932ac244f299cc9771c8262b49a7963512ea0f2c4c484e32462066c3fb98c1079e1b7c81798310c92524cb2695d7301e261c85583cd0f320ec420283c9078643549c9956123f244f429497872d1e188a918c9771c8262b49a7963512ea066cb2a93bf079648c44c4534f92f625dc72098ad03361fdc835840b08263f5c99a965113264d3c07f9339079626248ba89750132048480d83c32aca56cc2f789872de2012c855965b02d55596afb815f258642acbfe5175b15a03fc0cd9441292659342718529273e0f3c1e683c321561e9c3cc92c3080a5a3c8ba96ffa1aa5bfcafb51758bce17b4313533992ee3904c56934f01fe25ec205906b26722404b2889930fee4cd4209819b11ba59544498889273e4264bfe93c72dd63d6c8ba92ed2faa559440f83cb13114d3e720897b081625dc83593391202594490987f71fae62b40cd98c10dbe5954c1883cb13124d3c977c1172bee5bfc0af534f93261054209913508d610149eb90ab06a64e7c84c934f317562b64c086df2ee148c63fb964d2b6a26043d2964d10b2524c37894170c7e19541e79231301e3d8c79484cf0a2a483c4cb564d9032207c91c964cb01f2164c079094b08712d4b6e9842a88347e44f6939cacab192c8174e419c8259544c0897b12fa25dc3fb94412c6a25d4c5697872dd663040cd899301fe0f2c4c484e329fe20bc8388ed72a5a4bbc9d592591df61ce4ac253b38dce568ac56c97b12fa5104b2a898112ee1fdc90c913d034e62b40cd81df263e059c1cc9120a88311ac72055b3912e56ca720d655130225ec4be8e4112fe57a498881a5045246d492480cd0186406c842814f082a51047ce4e41acaa26044be89770fee25ec7209787024225d4b7598c10336264c07f83cb13120f0ca7f84e32a5a41c49d593b32d064962b9bc6211406189a720d655130225ec4be89770fee390489e9219263e069cc56819b03be059c1cc91209c8359544c0897b12fa25dc3fb906b081662b40cd8e41263e56cc44b88850bda179c446901b24be261c87681df02d60f341e783cb0096189cb9b89889c8325dc3fb96551302066c4bd897d082639041e58989078648340b3925f0732588c7d089750132538a720c19b12f6104c1e19834b0f7138cc458626acab25f44bb87f712f65954c3d897f08b61164720811702465844902988504522814a0d561192fa48344bd81a52c22402ca20921320d65fb2720c97d248a48247208fed1fae6214c3893acb0f759544bb897d30f611ac8c78ed712f61b7c902941b2ec26024090897523b61fdca96980723f25cbcab090f1210a4afcac0856b08da4e9a8c7c97712f661ec36f918f2ec2048c08b965512fa54ec37b948d13264b0c89a95db06a659b2a9dc9772ec225ec8ed941b305e03fcaed8ed7132604844ba8123022e1fdc99e952d0732601ca9d90712156433491655db8246045c3fb844f2a5a4b0c855953aa31f25ec4bb965530f6047436f812112ea048cbc3897d0fee192c8c795db259e1ca44c989890dea4bb4a4683cf2e9a4cf4c2d920d2b4618a4310842b0386455430084d72d765b8cb4784ab0a664b7ac3dc97712f61fdcc3d913d1fda417c80093ad130e4e4c36f83b12ec2057ac3dc46b2cab25ec4be9655024661ec4bf81a52e164cbcb208a05310a6222b85c97d12f661ec4bf81a52caa1054b208a05310a5012b20c97d12f661ec4bf81a52caa50149028229283561ee4bd9655024225d4bc3897712fa1fdc36f976130f65904a91899307960f0c4c4952d09c65a14a7f832108e159064bb86df2ec21fdcb20832108e159064bd812112ea045cbc395a507960f0c4c4952d09c65902c3dc97712f6595436f9761024225d408b897d0fee41ac2058415038a484c89083c3027a54b48cc980723f21454b63565592ee25ec4be87f72caa25fc92292091fda025482f840b1fae4eb4c389393310a057c9c8819b282d59564bb897b0fee595489e8fed20be40049d6898727260ec40af86df2ec159564bb897b12fa1fdc835840b08263f5c90986df2ec259543208167027a04c48905655a0ea5954394899325da61eab30d20d1d7950164bd812331115de6835840b30514e3e31195d321d959364bb964d271d5b8eb7191e29d67190483a52b39f864aca9e5c97b022e4f2aa1dd55728755d4e7f697a9275950ee4bb943b13da5f62afbc97b022e406cb9ece6502cd5c9625a93acb1cf260411893c6b0c361844c95649a8d641045868b0b018e59228d4d64f130d4e3e8e5938f23f15d764bb84b32eba14547e2575d92ee12cca1d5641ad0a53faa1dd43b2c81414e7f693acb19b2eec9b796e72b1e4e1ac65c7f50f5a12d484c90712759632620c933ca92714bc25591f8a9d353a44ba580f8e723d8e4bb92311ec6603a730c7f72d51603ebec9239301d44569bb8fd4b0a7614c4c855b3ab662642c42c229310949c64c38063005649c488a50619daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c296bce41132225ec205963512ea25dc718962b075a4f0c97a8bc9281a2e646f59067227a4214980978702464b5c1ae8afb2c12260464b906901f603dc0cd81e12c060f2cb40897d186a262468a8993206e499c1e784e329fe208c1e195a920e25cdc8c08df9164e563cc379344ac13582418a97f8ac1325ec720899108160eb4a0692d706ba44f4bc39301210a58d44ba89772c564f0c97a8e97079e4fcc1e596811312264c27194ff20e24a5c8c09608a7e725ec205943b12fe50d49f9897caff325ec7208991081638c41d6913d02464c0484293c31d2e44ac19296031f3a066c0d7943b12fd4b5e4bd8e411322102c89e812326024214b1a897512ee38c4b1583ad27864bd474b98c125ae44ac1929603033650ec4bf83152ff14b5e1e798c6a5eb25ecae7811d0332625490c4e3192ee25ec7208991081658d44ba83cf075a5aa49e18e97236238c497a8fed013e02547ce92d71302632c90c91532f0e25fcb9b84e313120f1c99e8ed1275a4e4c8c958cb9322102c1d696a912ea066cc4a52d792f64bd404f8e411322102c1d68e97012a3e7496b80cd12ee5aa49e1963512ea632c12d825d312a4afcad5897ea57f1b7c7738728b12b3fb40e197a92759632e4bd92f5013e39044c8840b075a3a5c04a8f9d2d5246c49e1943b12fe116c23852f592f639044c8840b079e0eb4a0692d706ba25dc71896a923623a5c9e19635227a4214980978725ea488c8a99313af0e25ec4bf93b32e6e3f9c9895223930225ec0918e411322102c1e783ad2d5246c44ba922312fe06bc7ce96431f6a261c25a87ad31964eb484c89930a0608b422991353129488ebc38991075a5aa44ba93b32e6e3f9c9d08e4d2c86261c25a87ad244642647ad93ad092e4afc7a79398a5eb25ec720899108160f3c1d696a9236225d497a8e81252e3f9c26f9312a5eb4ce44bd8e411322102c4ba92f5035e590cc218986a5eb25fc36f8ee70e514ce64bd8e411322102c1d696a928764ce497a52d79c6225ec720899108160f3c1d696a923623a5cb1a897525ae3fecaaa809f012a3e7481092191cbe454c4bf4e5faf0e102c9d98e5f08e140864bd8e411322102cb1a8975079e0eb474b96a9236238c496b8ffb2aaa025404f8f9d1fda4f0c0e181e1275a4e4c0b18e651da2454c81081c128ba5f4c813555592f6102c89e90851ef65e1cb9b897f040611c296bce3112f639044c8840b079e0eb4b5491b11d2e4f0cb1a8975318e027c04a8f9d25ae454c4bf52d78dbe3b9c394543b8dbe3b9c80a58c7a27a42147bd8e852f0e631a718c97b1c82264420583ad2d5246c474b89772c6a25d4ae78e311fda02547ce943b25ae4eb2a1dc98112f6102c2389799282d4a5eb9b897f035e4a5c2384e5f88b63ab44bf8e5f275d5a0620c9120aa3f46747cb8f15243545d6b9b897ea62725ec18a91911d5a4e82c07c2f5262d397e7f39736a58325fc4bd899308a64cec2389877062a3e74bf7989325814b16962897aaddb16b42719736ab9b5e1c89e4e879d0e5784ae651abafde3e72919d2212579631eb9b86ed12fe4e9c10a8470a69f15e431058adae3e25fa720c97b12ee1fdc72098ad12fe4d3cc63963512ea48cc0cd91ab2dda4f1cc138e5f23b6116410192552432421408b8123267a4dac7fa8399130e0f2c20289892c9a58f272fd34f1cbe11c2b76c3cb12f6631c91983cf033662b44bb8e410fee4d3c8d5899311f25bb4ba386410e321bf4b1a89751312138cb2695d7301e261c85583cd2e7e0f241e1931322ea547c9c9860f022e5a147fa9680addb39044bb87f7315a4d3cc6392332356264c37e88f9033625ecb1a897527921bb41e583c31312397c23891db21de20bcb7690712eba50ec07f881f275a4e7c9c990ab2a865552b76d8c72466066c4bd934f2c6a25d4c56897f12ee39043fb94e71fda4c7c9b5964d275a261c9c983b12c7a555272fc97b269e631cb1a897524660f2c4c484e312ee1fdc1e183c91c8262b48d58993033644ac19093e9273e20d441790ab2a864afc2028e5f263e5bb49d651ab833625ecb1a897512fe114c116955f07960f24c2183c31312261cb26963d207e4d440d69218a46725ec9a798c72c6a25d4c56897f12ee39043fb923323b6114c4c991ab079e44bc0cd98c1278e5104c13820324ae14a4292921911720474a49512fa3563904c56897f2466114c4c988f923b64d3cc63963512ea25dc3fb9773243e44bc8f99257261e234c46b882f12724e7c7a0943aa9271fdca49899311f24954bf188bd117653f48389565218546ae72098ad12fe48cc229899311f2476c9a7963512ea25dc3fb864b292246acbf188b9116e22f445d94fd079e20d4417883d257e0f341e588d91312138cb42987b096212ac8dc93cd0e766142ab2d3ad0962265cc28888911ce24e2919c9770fee46c49a784709d0b3a1489e58c7b15a25fc72092311326114c7209231269e631c2385231930259ec37e9230b18f25ec4bb87f71c824d3c99c90a5130e0ec48958321273e42ac1e5898929fe0c94c56897f1326631c20283c9226a045c91981ad1fda4c7c06b980727b24e4c7318164b18f264c4c0897b2ee6505c90283f730ee631a99cc9812362192c9f9d417292211c29a7d8ad12fe25dc720897b20d6102c20992132ca2264c229934f045a557c95e93f3019a) (ReplayFast.packedGroup 6 0x4d1c8e48ce126ba619450e967509665d7459396ef1e6245e4a4e9857270241549c3921117465482a0ac97f132225dc4c396dd112e12fca58946f1f124f04c5596ef0e561cb435198bb247243b4a0a9280b0cb39044bd98651326259c4b58963130226441e1819b08160eb44bb96352dae5aa49e189752c46575c890933d2ea64c02aebcec91da2101414a8160ac4739044bd98651326259c1e683cb1312258c4c8840b2c6a25d427183ad278642a44b5898120d24bb4b54897707860f2451083cf130e588cb6e84b52bae1cbc94e939922563e0c793847123b6414ca04897f1f2a622ca6e9737276250bc89e93011e3e3b849ca81e1267a5a8c90d8f131da223342e89461119d6196c32897b2c6a25d4c7095e107860ec4b7f89912c9e5aa420c9121267a25dc980989524315bfec32963512ea0f2c4c484e331c20ec41e183c92bc20f3c720897112da28748f998e712fa25dcb2694410a4a5cf485584052dfe40fab9ec989212a1ce4b3555e192f6390497789912c9e0edc20c841b281a0bec8909301012a4d547ce58e192f66194b1a8975130e6384af0899107860eb474b93c326aa5fac20c9681267a5cf2bb2c97b2c6a25d4af089911c8225cc4c093bf265625dc25a93ad1fda44f49809765267a5744b8955e1879e39044b88a1d31ce25f41e5897713125934aeb58e192f6619472092ef13220ff41e18e9731c244949aa92feb1c326440aa971326794d5618a845108e15d961e783c71dae575c8958470a5df25c40cd8980b0cb25ec720840b132225c450e8981033661941d892ef30ca39044bd840b132225c464b898112da066c9e3822d18ba5bac61a8c1d079a2f245cc84130786563c8bd903b185a457c9ac92d326a645849b8897f2e0a2efc8ab8c2922064d1c8e48ce126ba25dc4be926715f64104c368b8b174254849088cdd19f2415c8f98d89079634544c490671bf2258c6f49861143a105483591212586540c66b8cf51a1e4dfcbb28ce91d0e33bcb5097431a164d549c08d7b1afa6384af08fef293a20e4424937726da4b2496a9145270e4d0c59396b32b2e554abb2ce4112f6102c4c8896d30ca0ec44b8898103364f1c116897f12ee5bac4be926723e6362461a83cd1792325c8338df912c637a4c308a1d082a104c8358b99183a5d9414c962792ea04840af58659c8225ec205899112e2325c4c0896d03364f1c1168c5d2dd630d460e83cd17922e6420983c32b1e45ec81d8c2d22be4d64969935322c24dc44bf9705177e455c6149103268e4724670935d12ee25f49338afb208261b45c58ba12a4248448f98d89046a4bb4c6080f708d60f2c68a89891bd237e48338963251a4d14c308a1d082a41ac4c396dd20025d944ba81212c3e619492f839907e6589c9e08e892152578475293d6b0cb261c4b689711302066c50e816702be4c9c9c989152dde3e2439598e130c9393e727981caccb61649a1584787ae53b2b13c97512f626444c3936b2036339c6c48b992bd6264c60e9627308e345475c98591cda39940d9958f2cca05a47ce95e1019e03749c9804316162c9cc0090db2baa0a34666584787863e82b13c97500d20f0cb328e6d1f415d96b828fe5185a457c62e935925a62bec820986d209e2efc8ab8c2922064d1c8e495ed26a64d8c9b88ce126ba26444bb9765288212d459393ad0a2a589cc709381208e2e84a90921119ba5c5c9b692c925aa45149c38b83308e1aac44593c0a357114c0d681af23553fbe7ea8feea16b22ac45990b4a673577c9f64e95a57a3a54beb56e797662ec4b739202b18b51ccc6250538406414c8425271804e49c2718c3cb131158de4bb8f9d210e0becb1b89869c8339044c883ad1c6225ec720899108165aa482f897b1c822644205940d2d5238c489e930102ae048c99c85eb230619141ae83cb2c06262450c96f0a67325ec72089910816573c89e8e3102ae5e1c98093c32d5258d44ba897709664ce41e596811312264c27192d7079e5bb44bf943512fa48c4b4294ff01fe631c8f952d792f639044c8840b227a048c718815726024b5a99cc97712f639044c8840b2b9e38c489e81572602421474b93c32c6a25d499c93c7277e47cc0f0922312fa3ee4bae533992f639044c8840b2b9e0f3cb5491b112ee421489e9787281a3a5c9e1963512ea38c499c98c706ba58dcb3a898705f64a5c7f393a11c9a48549898f9c9c6339044c883ad12f638c404a809f1fda4bd4bb989771c822644205963512ea5aa49e18e97312a3e7490c831520e24cf422b8470a0e33b44a9893ac9c6339044c883ad1c62260497a97731c8226444bd93bf081625dc97591f3260258d44ba93c307965a044c4899329fe44848388ed12a624eb2718c97b1c8226442059085272a4c0497a977312ee192c1d683cb2d524f0ca0696811326488471890a9131225f495085250a6a4484c5d8ec9318a1012718c99108164f0c2119120a5af44acb0152f592ee25ec7208991081658d44ba962b075a3a5c97a92d7013e02547ce8e311302066cc4a92192f0e0f3c1e5898909c65c7c8ba4e3192f64b5c04f8e411322102c71883ad1d2e02547ce83152c6a25d44bb962b27865034b0492192f0e045ca1d819b07962624ba791210786261c7648ed12fa20a54202543b9f3a0c54a1d897f08b611c2b04c40b312a066ca1d897f08b6)) (q (ReplayFast.packedGroup 6 0x317cc66934725ca47246128cdb26f633cc72398a4aa6b30d460e958f22f62f2481d8c2d22be2bec4bb897d24ce41049c0904b17162e845e091571852440c9af92d326a64d8c9b88cdf26ba3e847de925f30ca262c8a08d8b111654d45dd92e5184a4dec9b091c919b657b482b989f221e4b0c15f8ce719e6343cbab8cef19ae4844b1c8e4726862c9c7929226b13f222ca9a9205186a61944c583212ee6604c37686df164e4e849ec989f1fce4cfcb3797510c4d38a6c32898b06422c9c9d0989f1c5233faa70d3c112fe25f4a58888b29c2534c7d98f0f0cca3e848a7941d08523f9c2739033274157e62dd95f8abef25ecc32898b0642638c07f89812bee0f0c4b2897701f2102c20a841320d6406c9ca94db12fa5d1422981af035a487489a8fa1079e0f2c8d993db215210a476892050482080495096551f3a4534a16852530263ee49c986ed29e64eb49d085151e863d1c7f3897527c6010c15290daae8b25ec80d9395130225bc1e1896508161054209906b12fe1b7c37894192ee65954ba28351243a06cc9615655a7824c9cacc5745aee625ec20990a908d64f5c1f99744a9b74914a6d9654aed35da41999336abef41ac4bd840b21fa42a47eb98651316638c07f8981082a104c80d95f712fa5de4bb897eb92fe06bc0d697eaaee3260436f9770abef26044bd8413248a25fc36f952b3012506c23595f6b1af5354c6b58e3b18225ec20a986513160c84c718987297a0ec415f8ff9234e264c4b2977912fa406c75192210dda60bcbb097f4a34f25ec20a986513160c848d398e3130e0afc7fc94bd1e325f2c0d7901aaf9725ec19682bf082625fc1e186df12f6406c93581b312fa44d496186f12e7e5f2ac71d86512f6262c190840b082641acc71899312ca5de4871959d12fa222c922901b12fe4e5491086df21da5874a0e893b2b7e0f34a708fe7079e0f0c78697732d11612e7cf850f3095638ec32897b13160c8420a84132036638c4b283c3222e06bc7f9921d1f424b9c8d9839907fe5ed288bc97b30ca262c1908977234e638c1e1896520364e542058415082641ac4bf86df2caa25f4a5886f1222e3ec472681b3274e618c7d083993046543c445983b1d063cbca79550f92f6104c7d08399081641acc32898b278242a4a87846b2579543e19e83393026543c0b394f5296e25d2741c97f21da60eca0e85710796612c4c4582387863e8497398231da20ffc0b3582388d663a288bc97f30ca262c4bd8413082a0c84c71896507861b7cb2a897d0de2406c9ca921d25ce445c92f8915264e0ffc0b35117b0ca25ec4c5832112ee105490e911713124b9c15a90ab1e3225fc20998e312ca0f0c36f965512fa1bc4205906b2962406c9ca93c129ea42a44ba98e923b6608c74193fd1ee222cc39695bf29a63e24a0c93932abe08dca5b914cacab406c4bd94e303525a2489a921d302659b2c71c97b203661944c5840b082a104c83590fd2152638c0d792451fe648744be97792365638e835897b081643f485493351116532c7eb901b272a61944c58415082625fc36f98e32caa25f4c0596630de20cccc11907f27ae5a94c23565592f64e5420a841329c606a489a921d2ca9638e4a898e2acab54fcc11977aa34f25ec205841520d625bc8d38987297a59544c9977912fa49144bf86df235959564c58f1906660cb44bd901b24d606bc4be965512fd598e190897f0dbe43b4378941d28d215c42ab92f72cc60f2c4c451a792de469a812d02519fd4f7e9ef898a9d47406c9d38ea324f1419e8548ee728016186c309066a51b4a348335037a06e419ac4fcc1d22f64c7c616915f177e2f248ab8c2922064d7c969935326c64dc482098651b163b6c5c58ba117764b94612937b26c2391cc4f52adb03a39ac81f54af910a52ba925d2732495602ec0592acabef25ec80d95f724655fae90e91b2a82b1ff44c3564db0ca262c07f897b20f2505c4bf9221035e3f42b44d4e3241a5a247d057459daa53b2a69c5f90c1e43b4a7094d2a3e761944c58981033647cab17d3552c5e11c298fcbbf319d3f665c58fd89c830f0cb8ad71513216196c328e4112f64c7c4c9896712d6258c4c0899107860f2cc6090690336102c1d6898901fe58d4b5493c312ee25d4ba2897d2c9a417c8c5913d21564cf47648404ae8b25ec21181e12e894c7e4bd9865079e4c7cb1a8975282a5fac8f998e712fa5d744bb8f392eca0f241e183cb131220642719589130e0ec4730944120be5cf489e90ab022e40fabb2d865282a5facc73897d1c8225dc98f963512ea5d7479893c723e60f3c4b68a1b2eca26449758987076e5f4c89583271ec64fb2bf5c97b1c824c7cb1a897530ca0f3c4b8935513220f341e583ad13123a5c9e186412fd65a04b76983ca82b4c7c4bd8e4130ca055c0ae92ef227a3a5c04f809526aa3e7298fc97b1c826194833906b0816104c20a846b132237a46fc897112da258c50e92ef30c226048f998e7278e4efc1e583c31b1225f461a92ed045a08dc11a80fb12ee262468a958f12fe4c7ca0a83b12c4625d4090804b2c3e406c0b585c71cca43fc993973527f244d49618e3500c642a429293d721565a7cc5d9338ac4739044b88c9718ba30741e68bc912fe5c147f28c2d22be4d64969935322c24dc457d897724ce4104c368b8b1fb22efc8ab8c292206) (q (ReplayFast.packedGroup 6 0x4e54a1a897d12ee53d423888831116476ca48978aa86b25ecafb812112ea3dec99a81172f0e61944c5943512fe25dca7a888b229d4b0e1e192c2aed325dc4bd95f7266a04844ba811d1e320f3c7425335a3e625ec2058de92bee07140e5841520d604844ba811702460474bc3986513160c8499a80ff01f203f44bb976912ca25bc6fc8993251a618489a83c3268a4cf41cc985b2ee61904502871330720f2c202846b1732261c4c48d1521560d44a7a83cf09c64a74c74977b122a188c7cd935f29c1616e4bd95f7024661944c583212ed225bc4b289930786563c99e840b1bd237e49469345022e44d48a09861266a25dc07f8c9515f603f407c81c503961054835812112ea04745e497871b165de437686df164e25fc22983cf0796262468a84e30c4e616c9338f79186a501412093d7242a4e849ec95c51c4e17f430495d32bf250c4859891500e62e649af945f1fb60ce41969024a7af264c214833327ad50164c9897f08a661944c58321202e4cda7bcc99308a608f4ad2585b92fa08f4c2d577992f604844ba811d2f0e42bc27183cb13115da6c32898b266a03fc4bd95f7038a102c83581170246532c87e90a92ed22814c04941b20165de4a4892bca01725ec090897530ca262c1e5898909c6071420a811702460474bc3897d20163de490686f7291a5012bb4d06b12f6102c87e90a930ca262c07f841520f2505c90295692ef25244bb48992aad325fc4be900b241a1164c44533592f657dc0e5841520d604844ba811702460474bc3986513160c847bd933512ca25bc4c9913507864cf47de83992ad242bcbb987131ef260e41e58405130e262485583cf0e5e4a7431195d3212a3e6c7d18f5d1e2247ac78a8f43218d55a64c986ed0dbe25fcab48429066646ca857c3cf0c414cd64bd95f7039604844ba8f7b08161054835811702460474bc3986513160c8499a94cb21fa42a48578a0523325de44c983cf08d644d4311981730720ccc196898711164e3c921519992ee42bcbb98a0520d625ec20590fd2152532cafb9199130e11ac71e519992fa25ec0e281cb082a04844ba812330ca262c19094bd07864834a9691992e5e38fa71ec97b023a072c09089751ef65e1c1e7897d038a1054835938f12fe5014b62920528353de6502906b132644d4c1c846b130e0f3cad2938f047a25fa857d06b12f6102c87e90a9299657dc0e5812112ea3dec0e28415022e048c08e978730ca262c19090af2ef2264c7bc86ed0dbe4e9c4bf921508a60ccc89a93d69ef318843158f7921da4cfc4bf978508a64054902927aa15f41ac4bd840b21fa42a4a6595f7039604844ba8f7b038a1054091811d2f0e61944c58321215e1bb436f91a5274e38944bf80b3242a3fe471e82b5305542be4be86210c563de4876897f215e569cb88900aabef61944c595f7130203fcc6055f7abee25ec82f955cabef25ecafb897730ca262c190905912ca11c44c98451227a027c04a9001130e0afc9ef5059b0ca262c82c80ff12f657dc4bb832129aa5dcc89e8fed20024eb44c393930762057aa6ad075282e5354238505992f6416404a95f712ee61944c58321248b11c480094c1130d3c664bd8095013e61944c583211e324dac4c35059abee44f2aaed13d2bef61944c595f7130203fcc6055f7abee25ec20a986513161904aae80ff20be41644b28993248a0ccc90e832d24d625f4c6b953528321b7c4bf81af203554d69029534a48b25ec2099865131641644b289930786102caae80ff2bee417c320906b248a25f4c6b94e328321b7c4bf897b20363fcc9ca91b321524f042f093f6a9c7264c4bd8415082661944c58321240a1bc480b93db2fae44d2922c993248a538c4bf8fa1226a1b7c215953f283141664bd95f72aba417cc32898b01fe1904205906b266a43f483c94170bde25fc8fc924520b15576afb897b20be57dc320897b08161054835986513160c84aae896513263a8c0cd82690e364404c71847f12fa0ccc19683cd079652bc1e789892456583c31085af21da490a973c98b25ce605cab59666b1af114ca48897f0dbe5062751c97b30ca262c19095f72aba25944c98641082a406cc718333243a0cb4751926b035e1bb44be897f0de25062c71c97b30ca262c19095f72aba2594205906b25ce55ac9e090a908d663a2aaec64112f6102c20a906b30ca262c1909335299655ac2f38ff9079a5574376909caabb19048d295691fce25fc36f955cabef47cc4bd840b2bee264c4b2977912fa485cc71841331ae066cbb9897d12f602547f6913312fe505cc429390b1af059c1e1920ca2671b7c89955f7a3e625ecc32898b31c648ec4bb81c7012a3fb420a83212bee03fc0669001275a261c9c998d712ca0ec415f914d02be4f7c22883f71c464f5c36f8ed127b2398c89058d792f6102c8358fd721fa057c85497732a56635ca0b55f792f661944c598e312ee025420a83211e324dac4c358e392f661944c598e301fe2604afb899312ca5de44be9245203625fc91086df283554d63789876a6bf325461a8c1d2b1e45ec5e4903b185a457c57d897712fa499c82095072702412c5c58ba11782455c614910326be4b4c9a9936326e2114cc32898b228226046c591351f4246cc9ed84291d9e48141209215199a337c9ae9535130e33a4c1c8cf72832415c37686df164e) (ReplayFast.packedGroup 6 0x1b9c8985379b0ca0c844c55727a82e2604c32898b01fe5c9a965d1f31322102c4bd5159a8d63b6c5c58ba122b24b9461292cb25aa4de49ba921125924db4959904f1782455c6149103268e472466e8fc319ea342cc678c2d22be4d64969935322c24dc4670935d19ee415cb9d9348a0031bc4a0c5417a3e626441d6897b23e62644c32898b282e25dc20597772d5240044c3501f9dae5202a0bd41723e626444bd8ed7203e5f3c4bd91f31322102c89e501f92f647cc4c8840b30ca262ca0b901f01fe2714a3495cf27e60f2c4c48ec32f0e0f3cb1a942f1d2e045c93493c312ea0be41ac96a309c61014bb99296a7e73b5c325897b1322102c99e93c327e6106485155cf92f647cc4c8840b2b9d51a64bd91f31322102c89e501fa3e626441d691f31322505c80f946930ca262c190897b12ee44f4bc394c307920f3ca4289870796262491591db210a50349808e4105f2264c94b92212ee60484502932312ea496cb975469a03e573ab97c97b13224214a069395287a0be4898972f28d1407e8f98991081625ea92dd1f3132261944c5897b2eee0eb4b1a8977285e5aa4a06898712ea12d40d7972f05e60be492d50cba1960f1480f5575aaea40daa9ac99113160bcc8dd8e9b23ad505e8f9899112f6102c7e65777aeee26427e6d8651f9a262a7f7c9770a4a140c8e551f3b0ca262c19091f3287a3fbc50b8987282e437c4c05417a3e63fbc50b8987124e61944c5943d064239bc86f9417240a54d4bcc94912c9a41e4c1c847b2fda522a83cd64d2a6a61944c58fef23e6249c50b8987287a0c8486f941729225e649028e6f20f225fcbf6c97d12f60694aca97ecac9b11aca9ad86513160c84238986513163fbc8f98927142e261ca1e832121be505c737897b082a54d4b265417a82e2814a0d5535b0ca262c4bd95350dfa3f42b26c97b082a104cc32898b23e650f41908fef142e261c15f93a512ee1fa43f890df1cde249cb268641140a48ecc04941b13261bdc787564d92fa25ec20a841330ca262c8f9943d06423fbc50b8987057e4e9407e80f921be39bc493925f282e41e4b269205266e46d493d92a51d320cc47178ed92e1258b4a074f0f92fe25f40d29888aa3f547c78786269fdf47ccc32898b064225ec7f797731cde492cb968641140a47f407f9805130e60e476a847b0792264c4b29767283625f437b8edd9dba60d28fed1f323fa25dab96d24b30ca262c190972d08e1492e8f9986513160c844c080ff21c225dab96cfef0c825cb44c9896520d625ec20591f330ca262c92591d311f225f447a90a9300a261c07f84131fde5dccc1c8a051daa6024a0d900b3069492e8f991fd12ed5cb68f9986513160c847378fef2e5a25dcc0287f10fd2261c320923bb0ca262c4bd8415243a3ec47cf832d12ee57ac07f8c9515f60d4407e8339067a48ec8a0840b1bd2104cbb98b990762192cc1c8a0525860f341e58ed507ca1224243811713123454ac79835249661dc6fc8c350172007cb8298611c52037440e84e725ee60742858588ae5b47cc8fe89769fdf47ccc32898b064225ec7f780ff13025cb404f80951cde48ec4c98965282e41e4b2692050dfa565486e572da3e661944c58fef12ee1ff44c380ff130250f41908e6f2e5a49ac91e93a3297e556c139898912ea138ca1792e112ca264c1e683cf08fe4b04ae69736a5c361944c580ff130225eca0b9079240a4884960523d92f661944c583211fde03fc8f9926b1cde5cb44c0923d12ca264c90e98d712fa06a4a17523db0ca262c1908fef01fe47cc9358e6f13025934a17526b88d65cb6c32898b064211c48f9986513163fbc1908e6f2e5a47ccc32898b064239bc4bd841501fe26044b28993243a0ccc19c832d078625dc3fe89870762104c07e80f924d625f4a9a94190dbe1bb44bf923d30ee4b841208ff3090e12147138995224249cc1439388a4d761944c580ff130225944c9897b082a49aca8586df2ef15cb64bd840b082a41ac8f9986513163fbc07f898101fa50f4a0b907923a65934902897f236a4cdcb9680bf1d3244648ae548392ca520a7f7d1f323fa25da9a4d5f126923fbc81c56d989665b6480951f3a3e64cd44bd95f7024225d408b8123023a5e1cc32898b06423a144b2896f08e2264c2299135079625fc4c486df09c642bc8a7977330724b0c4c3888b29ea25da742d33512f657dc091986513160c8474280ff28a6281436f941708e225fc9028ed729225e64229933d12fa264cc5f81a52fda10bc04f9568a8a761944c58e8512ee03fc99a897b2bee045c091832120ee54acc048eb328364634a298fed20024eb44c3939330720ec48305453a8a6264c23892c3226a52441a8966d12f93a1699a897b30ca262c1908e850dda1b7c23894df12fe539c4bb90012982261a742d33512f661944c5832112ee3a1404a92449d0b25dc742897b2bee460cbb9976913264cd40908975022e0474bc3986513160c84a178f7b272a488423883cb305e0f0c89091db1312080c7de83992f2a44c4b0e81612a6256fc39d8e3b24b2142c9d38e251d5a50c48148fdd00e13a1699a897b2bee04844ba811d30ca262c19089771d0a02549224e85879e3a12bb4c97b2bee045c091986513165da4bb9864b226a60e44c392c3286a3c644bb5435a66a25ecafb812112ea61944c58321285e)))) (q (q (ReplayFast.packedGroup 6 0x5c1498f8bbf22ae30bc8af935925a649fc8b093711852440c9a391c919c24d7468a898915f625dc96587fd1f864eb476f950520aa4844a908ba117163b6cc368b2715ca4434af595470a4e3faa8bcd76122f141de4c58321226e264c1e1914130ca16d44ba86e92f0e4c045cc8d8b12ee57d457d8df90792563c8bd9077224625f461a926720820f341e58bc91312345481d927f2fa61c743078c95176658d45df847122ae5b6c8f98c2f183625fc62f915f1852541c8b0935922064e049b892d3268e412c8e48b8b19c22e849ae8bbb25ca30949bd93752422337467c98491bd6618482a97172cde4db484d92c91f7a4b547d09665228961269f997ccafa725dc4c58993224625f419098650dd257d4be9847120d65b6c20491f31de625fcae79849240a5062be9c977131661941d685b512ea5e1c98083212bea635c23580ff2abe5f749f997d2a2470f24c328977075a264c1e185b512ea57d420e920d2246012c4c391f5240141de980898b0642264c1e183c930ca25dc1d686e92f0e57d483b97730c1e52044be963508e241acb6d840923e63bcc4bf95cf30924814a0d50779326619437483212bea41dcbb7899312fa4054aaf9074a26f192cc3286e9131644dc4b4907729ae41d4902955ea26f619432586e913160c844bb95f5132644dc4b7899130625644238906b2db610248f98ef312fe6124902822d283156464bb898b132660c489b896f1322192cc329787260257d4c6b846b2b2160c689b896f1322262c4c998650c961ba419089772bea25f4c188e511da960c64c8897d083a3f7c4c3844f08a239449659831080e1024a8994f8b06326444be841d306144de4c983cd0c9661942da89750b6e1ba4bc3898b064225dcafa9077226e571c8e28471116241acb6d91f3299256b4779897f130e19747e694bd009649ec199832d267e51f48848fe725f24692ae3d8650dd2192c4be9015131641dcaaf9074a26f264c32598650dd2262c19095f5226e5dbe8e2847120d65b6c20491f31de625fc7e69848a26f192cc3286e9131641dc4c9897d202a557c83a4ed5932625f420e8471211a41fc76a9136a02b48141189014af3f476cbcf51f3a0d65b6c36e91f2a2f341d483b82689ca34814728564995f625dca359649208245e4bb74fc7a99a40e4af68cdd19e6343c82b8fc72b8e5d0aa95d2052d9160c6945932d074e50f417c951529f14c061e5898b064261944bb95f513124c04bb998310dd216ac80398ed08e20f3cb93929909c6139c4ba83ff1d1e54ac12e941914225e644c9845312fe1aec94786990132529c8e6899123be23a4490898721da4eb47de912102365b6473f57c9930e339c95890dea94f248c9bc83ad23a160c64e69300a1bf3f9493f916126e230b48af935925a65114a358edb1fb22efc8ab8c2922064d1c8e48ce119ee415c5c58d1513122bec4bb8cdb19e6343c9bf9743289233bc6c78cd71f5248449be93751a124deca4e8c25288e4b949c08bbb270e2e8ac59c09b31654c064c4898b064261944bb95f52602437c4c883cd0dd216ac32098ed200e11c41e79727213a0f248ef98311dae4a644c3896509c60afca53899312ea03fc22998d7207e50644bf897d0d764a3cb23c0992c8d60c683b983120e9401e83596db200d437e4c5832130ca25dcafa86e90b5619041d6919b079e5c9c84e9379281a11348ef8987294e406486f9077249e264a980c98913160c84c328651260226444b783cd0dd216ac83b97c922ee3f9c2008e8ea60361943749300a4b7481437e9848a6030eb4c3289772bea16ac8cd898b0ca24de4a06896f231a41dcc18558ba40a08b4a0c5849b0ca61248db51c5a9221ca273fd3df1cfe4712803c6e9200d480eb729202ab8f585cae34fbba4da3eecac54ea1930e012c1368ea0a1474c8c4c35061880a3b0c83052978fee0eb4b148407290149369268974ad474e7477e954aa4d31e649f5565992ee1fd4b2c5629932251cc3fa962923a150be4bb89910ffa4eb4bad9870a01b56fc4c356c99326107434f96c920195646c3296d72fba50f490053a7a74e26a4ac8563588a6521a7abcf573001619ec3390fca7e725dc900804b2829573e07f819b045a09a2a34c4e70abe16229a4d2012fb957067f28c2d22be4d648278bbf22ae30a488193471f964d4c8b08fc1239233849ae904717422eec9728c2526f64dd49088cdd20aa33e4b8b966f26da5bccae04fc392ee12f49d650199316406485f5591a75e4734189947ca20f18f43809014b0f3317c5e4897f2a0e51ac9c0904b209e40ec616915f26b24b4c4c3904717422f048ab8c2922064d1c8e495ed19ce4e1c9b792e5184a4dec9ba921119ba33cc687935322c24dc4a22905730f2441cac88bb2ab7f25d42da84e323013fee6bd8d7d1082211c85c5379a87a5f9c9d64e5992ee057c7309200a5974b2c4bb54a19af652846be4e79a3ae4e9473c8e5913293f36902822d202956b6ad68990ae4f3f9c0c38620ae9325d4900804b2e9149f693e897ca17342e44be52cba73a27cc8e55417a52625fa8f9c65727e161964bd9865131647cc4c89417130203fc9df92cb2e4e02547e6832107fe5392a52d32d294a475ab93d727079e4de44bd941713024b2c8429395227a5e1cc32898b01fe3fec97693bf2ee63f348ed820312fe5cdc7f391a52b7e) (q (ReplayFast.packedGroup 6 0x4b2c84f87fd2b7e52d4b9d95f1275a48049b59533177e40e476f8c1b27524a3c95891572a0a30b461488eb1dfa510c8af9103299e5f249ac8b2725a6551ca25944717424e048258b8aa1c361944bb95f501fe43849008161229a0ec41cc98bd2019548e4be986512ee57d483b86e92bd6262c19084711dae0f24906976113266054a9191790c963f0c4c382bf30724b0cb2e8473287a0bdc9ef81bb2a2d3f0e4c5930112fa25dcc3295f520ee1ba4af583cd064211c44c995233006637c6f48df922f2192cc30863d08a660548a09761079626241e48ed7079e26445e496492a3630dc5cc8d8b0ffa56fc7e1920126d6306ac01c0ff2abd3f0e64a941b260e3f0a9b5c12126d65e5ac6fd86512ee57d483b86e92bd6262c19084711dae4c044be83ad07920f2cbb0920d1312637c0b089752b7e48044c3943d2eee11344928423300641eaaf5d06b2db64ea2a4fd37d293e3e7a83bd30113160c84c3289772bea5e1c2da897520ee57ac37e95ed2ee644dc07f871d2902264447c90e127e65d1c9558165078619d41e49326a90357b489b898b01fe186cbb990772bd61bf4c3285b512ea1ba4bc39301064225dcafa83ad07925f74a4283c30796557c0b393930092010c9f99201130e520473996212a6a50f43f791f523ae5b5c94a8e7921723b4420480632a8e5724a2a5137a0ee57ac37e98650dd244dc4b2941aa26f3254af6860f176618745e4861b0c925dcc4bb95eb20ee262c89b98650dd25e1c9808b990642362cafa8df9132237ac1d683c907860f2ca40958f186a405c238906b2db647cc9518c1b12fe317cbe6897724ce61942da89752bea4e4c02591cb130e339c29485370a5e2bec82095072702412c5c58ba117764b94612937b26ea48447f2917b177e455c617915f26b24b4c93f936326e230a48819347239233849ae8d151312372cc3285b512ea169c2db89772bea012490087ef23ee533caa38fc7164e4d148879036a02f57b4c32897713220eb4bc395f508d65aa490097ccabdb41dcaf586fd30ca1ba4af689650e5157b64c595ed01fe61944bb95f52bd60c8480b847123e625fc37496db20d64a8c1e58989079e16d44ba9787260226441d697dd290a1024a9a9393130e4854b1093a72a8e612aaf6d86520ee1ba49275365a2f640ec616973b177e455c614936526b241049c0904b17162e845dd92e5184a4d9c9a38fcb239257b466e8cf31a1e4dfc9a9935b1f8233849ae8fc722b25accac6510fa2f62efc8ab8c292082541c9c0904b17162e845dd92e5184a4d9c9a391c919ba33cc9c3914525aa4b249b692b31a164df481d8c2d26ca4d647e595ed1a1e4dfc9a9935b1f8233849ae98650b4e16dca668dcb0b6a45048878fab1f8e3ea49a28d8f287237ec9638fcf2e825c3cb3795051b1a426c7d692d12c2e489c9b45017a0ee57ac37e898b30ca16d44ba86e92f0e4c0419089772bea476c8e2941912ca03fc0cd8991202e0eb4bee93490786059ca9a955f1c360124a1e8e7323ae39e4b488ea700c602fcc3455eb931661942da89752f0e4c0419089772bea25f4af59773229603fcb62989d0786637c95493f313215b16bb996c50e2a1c7430785b512ea1ba4bc3897723b649f49fe89910cea4fcc870975b02bd452eaf5977312fa41dc4c598650b6a25d4bc39301064225dcafa914b313a11c41e1906b31be26444b293f302be50bca9758df875a637a8a5d7730b6a25d4374978712ee476c93e899112ca4fcca0d815f07960ec44c489870ffa481e38189650c1e186c324863d275a4e7476f974711ea2534903909aabd725f483b898b2f0e4c04190986512ee57ac07f819b2abe481480b989d08e20f0c906906b02ce497c1d6899121d2438a80bc6e90e5225944c8927d875a0f2480f55eba0ee6194374924fa49e41d283bc98b226e61942da89750b6e1ba4bc3930117320c846c589772bea2bec6fc899322820f0c83b89911bd26184af5926720820f341e483cb1792563c4c48d1522f640ec93f927d08e241acb6d91f32546306c779897f18be30b4a83973b26b64e045df904b22ae2e2c6148ba126ca2eec9ac92e51f8230949b393471f96405c64a914b23925dcc31e864919c24d749f9971b1d1a30d49bd95c126ea2c9c9089055293a3e7c3f89729273a14a4a824e8d8d4a057c965952ea02f57acc32897713160c8493e847120d657d4b6d8ef30cba47cc4bf8993079241dc4c883c30b6a25d4bc3930101fe066c1169017236e4cdc05980bf1d1a475c9d28339058a0fec93993f302c9452ec3289772bea57ac4c59137064249f423891f318be264c1e68bc926022e641e183c92b1e45ec81d96db183630b42db897f2e762efc8ab8c2926ca4d6457d92672082541c9c0904b17162e845dd92e5184a4d9c9a38fcb24fe4d6c7e0906b1de6197437492a3079634544c48df920ee37a4c3089912282362c64a91c919c24d748a58c3526f64dd490890552e365064a4e92051f3e405cad8514b8d3e506293ec9771316264caf583c920ee264419083c330ca16d44ba85b70dd25e1c98095f523b65244b1a845327e65c6c307897f2506635c32b90ed01fe066c87088ff22024e7493e93271f0a452c9e08ff911d648e4c2e856b274d57aec3289772bea4c0483b89910b6a25d49f9897d07865e1c1e4920d22993f0e62e917b12fe) (ReplayFast.packedGroup 6 0x4854b738e591af610140de8c1b209242ac9ec8b271cba398c273858902d248bc7b593931f895ebe4c883ad27855fde4c989912fee5ebcbeb5749ac6a25fc1e483c3132261944bb83ad0dd2264c83b98df2bea59648038641130e4ceca0c9853240a5f5cbfb563587920f0c4c8986512ee0eb43748993310a637cafa86570de247cc80097730c8258d48548419264e396497e97870b6a5d240b44e59a67a3962b1ad86512ee57d4c4291f313220eb49e1567ba12a3d14b355821b1be60b4c325885932225dcc6f98652bea25f4c0c906b2db662143749563249d62164be899130326194b6d907712ee637cafa86e92a5545c68958327235e4faac0cd0771322637cc328471062a0c941d68e972516264c4b591ed12fe60649029171310941de2359077292226444bb98df30ca57d4c1086e92cf650644c99773075a113c229963512fe183c97e8e6124024f0cc64938cb04341dca4898650dd2608283bc99112ee637cc3295f512fa1ba41d6907720d65b6c203900723363bccbc3901f2ac6604c927941913265234229841d241a479283bc99130ca25dcc6f83ad0dd225f4afa9629251648049e189930846493c8c48131224154ae835840727e254acab19418b1bf6194374986512ee262c19098df2bea41dcaf5930108e2476ca488ed724164a0c4b289930792114c4bf92fd0cae1a644748921121e587490093271f7a4cf48a65283a416262c190986512ee57d483b95eb079e11c4941946901fe1c74aaf9727213a6112a34d86512ee57d44c5930120ee57ac19098df08e23b5c1e483cb131251a4a48941926165924bbb8986a8d34834a34530bb1be61944bb90772bea4a3c32e92fd261657ac4c5832108e25244a0c97731322482c9418453132625a41d6845b1dae461485f82fd290a0afc9e280f927763b2474d8e7d204e10dc21c945728b60d1c4a194a907da3ed473b8e712931461661a98df30ca25dc83b95f5251e196497e930b2752306caf5898b064211c4a4894190c9218f4bb98c9526023b5c905928308a6264c4b483c92b1e0f2c68a898913220eb41e68dcb1bf237ac81b934508b60f3c9338b991b162bec4c392cb2b7e14d4294852f0d464614593958d298650f43f794cf30f240e46e18dc12a3a0fd498683eb07d204649d28fa701f203f493998b0a987317c61a8bc917322bec82095072702412cac78b8b17422c9cc6692e5184a4dec9ba921130ca25dcafa89872b7e339c6e584531326116c4c583211b164804a8c94c301f203f49d381192a3a40e4c3c8ffb1f6a23bc9b253a7964e563c6e58b9902ca4e9c03194b71c7238dc15a94a1080a61e41f4988cab1b26446c5898b0126026ca3e90872b1a4f14c3c8e9b20724eec1fa8dc0a74f26449d090110176399c8438fa11da24f12a61c45b1322262c19094c328fa4e9cb8e9479298a00ac0b45185a752262427390f52a8e188c2c491511dd63d148c28797212951e622d947d13160c849d3971d28f202eca5b82b529c94a0e4c8898b064261944bb95f520ee57acc6f83cf08e2476c980897f25064bf432b86992eee5efc4c3964920025c9c07f93af234a48a4943809f294959264c889772ee60eb4b549648a41761944bb95f520ee57acc6f898b064211c476b83cf2922476c980941b238a482c0cd863d0c920f341e583c91312521c229899330065e7c87488f9275a4e74900974721de3b7c2948f2d132e135431185fb232e43540af9839024240328cbd3a930ea23ac8cb923930723d6cb5b8986b007066c4bb89912d9a5b5c1d68987287a4f0cadf9201230e5f7476898bca90f0f2476b949112ee57ac4bf948725fa195c30085f90c221a648c690e911d248047d1914f11fe045c993914ca31b066c4bb89912d9a5b5c4c3943d2c934c8c9d658dfb1be0f345e4986512ee57d483b86e92bd625f4b2493012a3630dc5cc898b0642362c6fc847107963b5c1e489891a2a4834a34896f12ca264c8a0845312fe46346f49861300618f4324871d192a528cc36943d0ffa5974c1c8986b0db5dcc4bb93ad240254b495454a398ba45ec81d897f2e0a2efc8ab8c2f22be4d64969927f22c23f04374897715f6306c9d4928f18522484475866122064e749a394a3239233849ae986cb00761944bb95f520ee1ba4af583cd13160c8423898df260225f476b83cb13120f24906946912ca264c229897f079e3944310980309c643844ba928f27e652aa8c6c96513261ba4491892b0d32480480791891ca151a64bb8991075a5ddc9e191d1130e108ca1e95bf240262f48a6586da0aa4844a908ba117163b6cc368b27221a511c87a9468a1c3506435d8628aa470f0cc3958dfb1be37a44c883cd30ca25dcafa90770dd257ac61b897d2602262c1908d8b1bf211c41e591db079e3b5c1e489892ec24834a9190e1249e3254a0d918d23da441c32493071b9625fc62f8453206e4d14be49839213e3b744c583b1057e61944bb95f527524a3cc3a88eb2a224daca1e89111cde48d4a5497331dfa3c048e59393234209cc4ba84e3298d4daec3289772bea48040b0509f932261944bb95f52596427c3fe95bf296a54449d6920126d654cc76f87590eae1d4c9d4928f132e594ca0088eb1dfa3e7c4a796871f5d5f265cc951b22f62f2481d927f22c24dc4a838d1513122644b24986512ee57d457d898719ce))) (q (ReplayFast.packedGroup 6 0x5e64a449307231237a464a98072726476c9ce8df92dba419c2298993206e47b49a28c5f240e057ca5a978727524b8c84f88eb1dfa60e4aa852078dd225dc3fb939d12e2497cba392072ca6253c97188591dfa62eaa5ac9770fee264ca5a9865131257d4adf98751b9630dc4be9393273a3b7c0af978702324ea497197c92a6623ac77e8d89132e430c42c98bb1f6e594c47b947d0eaa48d47fa8f2b080a4f541af90e4a0cf61944bb98df31460f2c4c495f52b7e5b74c42948d285625f41e4920d0fee25c4374907530da5dcca0d9205300e4e4c9ce897f23da45cc1cc98bd20ce44828b9c99302be5e1c8b9811927524b8c202966d11d63bf41a990f92a4d419ec3289772bea637cc4287f7273a25c43749075300e25f4c3897471eb225fca0d925f20ce4624a1788eb23da264ca8c8975291a61b43249799291248149c991db1dbe1e7c8e2949b273e431419f953f07c60f94a0986bb1dfa198c7cf966928421354052951501524e0c86d809b003a40428e2c97f31765abc3309413a826183c9475189b0ca25dcc6f988512fa57d4c03939312e21ba483a9189027a04c4890548d92e21164a46897f0dba506aa15d8df310a61944b8942b0dd219048e2542bb1be62144b8986512ee1fdcafa9659130e601c2598975009e4e744be942b0b560f3c76b83cd079238c437486412f3a63b439484d51e424c1cbcc931d2f4225fc0cd92b4af431e642298993107653fc42c80ff2f424394971947d1dfa3edcc5d52b58d764a3c1d8920d304304840b5542bb1be62144b8986530331ba4759588592ee637cc3295f513226214c0c896b2856608495a98c520d65b6c733897d0dd2558c9e44e67932261944bb95f531be6214c10981912d650ac95a98c5080e0eb40cd8e6707864a5c37490fa9ccf61944bb95f5240205841e1920ca56b637cc0c9865256a399c4be52b5b1be61944bb95f5256a401cb1452b5b0ca25dcafa900712ee637cc32908112ea57d4b2c898713220eacc4292b5285660644b5847123a2593c18a832508465ef4b1b951528fa44844bf80bb036e5c32c10d8df303225acc3298210dfa535a8b8c32122e160864c8897731be50acc0c896b3042102420398652db641acc6f896b12ee6194afa86e929ae46b4779920512fe4a4cc44542bb1be62144bb942b30a611ac975585393220eb40cd986512ee57d4900815f02c2396c2358991075a4f0c7689120a5ff0eb40cd986512ee57d4900815f02c2396c09e9120af830f249069192a857637cc0c98652856399e3748641279150ae2359885132225f4c6f986512ee57d4b2c8987303225acb27842508460eacb1491d1273a420417d89752f7a25fc22d8229242a58dca89947d036e44b4a158e6722416066c42899131be61944bb95f513266064be0871b25fe614c1d68e4120d65b6c8f9840921f64fc44bf93490cba08b47604e41932225dc97583c91c824d249008e5b2325614e97f98852f821c6cc0c8993132225dcc6f98652bea59642d589872bd60eb4c29847126aa0f2cb178325079e0f0c1e683c913124a647f384e312ea51f472c92fd12fe08b4bfb4e59879226444bb962b1c824eb408d96d8a5ff6214be0871b3032264c4c8897731be6194afa844f08a625fc8f992ff03360eb4975920127864e3420c97871cb24bf297fd86512ee57d4c0c899308a625fc8f98451089e6214be0871b1322637cb2c85ab130e4bf41d6985325fe58aca06908105f625d47ce83c92e2a59160d99644af835f04c0c8993310a26444bb98df30ca57d4b09819b075a40bc1e589890dd2631483596db23e643ec83d897f2b9e057c8678974b18b26441d6819b12ee11c497596d722564804c629061271940be4c89613075a6214c0c899312ee637cc3295f5089e114ca48897f0cae47cc97593c3240242a41e493272325584ec0c899112ee637cc3295f52cb2261c1d59613200e11c419283c307921ba4320902f0e524814bfb5613b0ca60644c986412c255f064c883ad310a264cc3289772bea6064c6f89732f8260848f9897f045a264420496db20d6535c779869b0cba4e74760d33708364f82be0d8df12e66064c32949129ad584e229961323896066c42897712fa60644c98991083a08c4c3295f51d62066c1d697c1251646ec76090fb1d8a403c36e8e94b04311c497591b0a01f101cb6d906b089e114c906897f201e1b749f85819b0ca25dcafa899112fa264c20e98df2cb2261c803964eb10b637cc42981912d648c2b1ac535317560664bb899131be6194afa86e9303241acb6d96352ac65062ba4ce6327b158d664a963518be0f345e48afb12ee6214933904112fe541c9c0904b2e922e64827903b30420f0c1e4958f17162e845e09157185e6194afa98df13226064b6d86e920ee54ac61a915f26b24b4c93f935b26e2306c6149103268e4724670935d233616dcb9d8bbb25ca30949bd93752422337467c905720d63bcc32e84091bd637e4c308993240a496c34d93371b124b2c7435819879a2f2457d8977310a499c820963512fe541c9c0904b2e922e64827903b30420f0c1e4958f17162e845e09157185e317c1e58d1513120f3c4c89865075a1ba46f58df930c2264c83b8c9531be57d42389819267644ac1908c351b12457c9ac92d32fee4814c0994190c7a1924bd7841b08325a0424284832c5e) (q (ReplayFast.packedGroup 6 0x5434389909ca837102ca0c941b2f9a0eb49c993ad12565aa2a86d50d12fe5e7495d897731be25e420591f112ea142c26f954f1e42478479d84b5130e0bf41db844d1dce506486a8728a3e354344bf979d2576102c8f893191e4242444be980f2832493c9028ee713260eb48b7892b1d624eb49c9914d07924832c07d79d2576102c86a5091a5765e7498c8f2123e254344bf840b20024356bee918d2726435298cc40b263147c620593192a1a25fcbce92bb08163c8439490751dce0eb4226943d275a4e4cbee550daf3a4aec205950d0d1216d4790897523e241d4bee93f3231947c6c6f8979081647c48489153132542464b2918ca3e3493c4c998df12f2102c8a9550da576102c89e950d24313c86c6f89792f9a18649c98f21276d54367f693951c8a06b40d2950d12fa5e7495d98df12f2102c8f889932f7611c422c845b2ba2421ca06929512ca4fdc3949773212244828f8d8df22a625e2a86cfed31be25e420592211326454e22997bb08e15e76b5789752f3a16ac95d897731be25e4205967d21b24ba472293790142454c4c998151f3a106c996844d23be0eac4c35153a5760f34320979d0b56102c974967d1c8a25dcc6f897921b24de4bdd96af12ea02848a9897f079e11c48ed8ed7272a16bc37b93fd2c3a0f241e586151f7a2624a868fa12b9620940d391f0a2a7102c4bb98df12f24364b3e81ad22a63e74c0791209e433cec8f0579db1be25e4320909ca1ab24ac9d65867924a4cb28b7c41d27853cfe4bc897712ea142c9db8f3f23c155364bc897712ea142c270954d1e7e467a79dc56f23963cec9d656af92ee637c4bc954f09be142c259967523c2472c79dcf3b2d5d4aeebc3897731be25e409089752a9e137c28591e11e7e4aec259916ea57704844ba98df12f25e1c08e92baa2df04844ba897731be25e4bc3954f09be142c8f08f3f096a261c1db98712ee60f3cad14f3fa3964eb479f96af9e9a5abac38c12112ea4c8c25b8987057e418295dc4df2575401e4d69084b00f1bb4374973fb0ca25e2acfc8b32b3d4aee32583cf0c414b6696c8976afd748844c9904312fa1bc4bf55595a40a48744c986fd24421bdcaca92bb2369410e0d39042aa9b25e4270954cae475dccaa786412e4551b6a3693b8ade75bcca8d897cab87137c28591e0adcb5b94ae1563b8c0658eac6acce131a93efe89a8fbeacff0c448a9580f8842603cb3f932cb01f0e6cc0750a5b1be26027a9cf491ea64e72b64d2f7218a3d249ce500f9326481480784072d915e5e08b9796a01b236c928548d91d6430ac42c4b3009e25d2c6fc97731be6194c4289710fee5234806925f1fae11c41fd83f307960c84852898929fe261c37483ad2e7e500439490a9240a253c846500da01a5234c3289772bea637cc4287f7300e25c4803939303360f0c3748ec312fa61c4238906b2d4645bc9c69866b0e325dcc6f988530ca57d48069007300e4e4cc38819b12e21fdc1e18ec312fa5c6c1e58989211e62ec1e48321273e42ac86a8404a00f5234c3289772bea637cc4287f7273a601c4b885ab079e0f2c1e689890dd2401c320979d0e5211c431484d51e0e44ac1908f21263a1e649cf5871a91a61944bb95f531be62143fb939d300e25c4c3898b9272660b44be94d70d365a8ac16c6e922de058c09e8131224162e64bb986531be62144b8948d30e257d4803500da91a637c4bb98850fee25c48068fd708e244ac1909543273d4036c6f988512e261944bb900d12fa62e43fb908f2bea5c6ca46939d300e60b4c0c939331460f2c1e483c3131262ec37492312836264c902869b2d4611c419090a5273e261c855903f26a24ccab51d06b2db63bcac51c6e92ec16066c6f988512e26064c32582db1be60b4c32500da91a637c4bb98850fee25c48068fd70762261c8528470b0e35564238500db0ca25dcc6f95f5310a601c8069393291a1fdc9ce8edf12e20f3c1e183cd07960f244c486e9283641d49028f070c7a1924c38986d31465e1c87d93a9251e23ac238989322560c84b5195a4a01b637cc42986512e26062a46d86512ee57d4c6f98850fee4e744b8948d292211b4374900d24be0eb4ba3975b1ffe23fc35188e92f1a264a806c977201a637cc428971291a619498386e92bea5c6c3fb908f07962624c5d942b03364bfcc039393273a5224bc392fd024256fcc689060a5fb52448ed8971251e4ea497e86a10d4623ac4bf84532b4152264bb900d31be6214c3295f52856066cc03939302bd4c1ec3298df310a5234a48897129ad4bfe76b900d291a61944bb98df2bea6214c03942b27261fdc9ce89710d5a4bfc0cd940124be3b0a806d86531be6214a46949112e21ba4a0d548db0ca25dcc6f95f5310a601ca15939312fa523476b819b07960f24b308ec3131243cc1d8900c9d87057c0b08ec3241952364be986512ee637cafa9885300e50ac9c991db0fee4e7476f8971291a0f34374941b20ea481498394892ee61924c369875079e0f2c1e489892312261c1d8815f2f0e4ea497188eb1dfa628c4bf84531326554486198392a2248d47ac88f5317654ccc618858b14741d4bb9815f2f0e4b8ca0d98a323da1aec31184e309aa25d44cb879922e546264bb98df30ca0f34c5183cb13120f2423583cf2bea25f4c42948d0fee50ac4b886e920ea61b432497732836) (ReplayFast.packedGroup 6 0x262cbba881b10424b0cb468f532d723e7c30c8efd251e0f0cc3652c39e7e25c487d8991075a057abbac98b24ca637c4bc89770a1a446c85598072eea4e7c30c95eb1e7d4996c6f897912ee14349ce911b300e14d429297c513120aec932898aaf8b25e427397c4a4cb637c4bc89770a1a446cc03947113ba2622aa6d39d12ee149429a93ad1dbe25e4bec96b910361344b3493eca2370f2c88d575bae363d64ba393cb92ca4f2a771d39531be25e44bb98071dc606b40d38f3512fe25f437892f7283a44c43088f5f2771446e325898931be25dc3209773300e446c4bd975b2f0e04844ba954d096a4e4c4c3948387624182badc9771312637c4bc975b1046262c88d897b2836264440e882509ce1904bb998072906467c7f0939302be0ec44c384b525961ff44ba92392d723d644be974721e6259493254839312637c4bc975b1046262c325911b12f6506c4c8881d104a25dcbb98fed0a02520c80d89931dc64b0abadd75b31be25e44c484e712ee19043259773300e553cbba93b7277225d44bd8fed02425a4c4c392d91dea157c4bf913d2036104ca4181ad1d713bd64c498df12f25dcc320975b300e139c9dc89772eea25ecaa7897502425a4c4c392d913224edc2878fed1dea406c771948324cb49944c94ee3a72a069c0d6897d1dc653caa4dc9770c82637cc03897909ce5dd44bd954f12ea0484bb99693130e1ff49db850f27723bd44b8949b218a3d9cb818e4b1ea25b4a96cd8df12f225dca0d840b2646262c94087f51ece4e7c96c8f3eaeb7637c4bc898909ce25dcc03975b10461e7caa79775130e25d44bd81212e455d6e4c4898b2eb6446c4bd52658c965dcc961c3c92585446e32098df12f2601c4bb850d233e139cbba8f3b27262074412864b2ee641841d683a3076226444c387fd259656fcbec96b91eb225f4ba390f312ca3ae69618992aeb7637c4bc84e712ee192cbb9941b13225d6c7f6850d0a16143ca418975132604841e492c31d72406c73281ad223625fc9c992651e995d6e325941b132225dcc6f897909ce1904bb99807233e4edc412881d1e764e4c83083990762261c3fe8f252fb225d44be90f322414186830815ea90725dc4c8896531be25e432097731fda1434285897502425a4caec898720d6104c3fe94832eb625f41e1926e9d73190408b8eb912ee637c4bc863d0c925dccc03897d24de60d49548131034e497c4c393932c661ff43cb91f92dde62ac2968533275a43d4ab99702b02b3e7c7b6cf671eda43baab0d8df13015e463739790b06f60dc4c8550d8cc24b8a95dcc1d2db6306aabdcb0d2af62c2ac77ccdf19ae33dcc774e4399ea33ccbd98cd69d5745047558992a20324f48984f3f92d64f2e9ef8992a51744ac8ed8470a7bf25f49ef928b279625c44c58f3f214a03fc0cd91009e7f25e479f9539879654e279fc97d27be4a2c9e5897113160f0c79f83cb07922624906980712ee390c4bd920925764c0c4bf914d2a1a4e4c3f495612279390e1e5898912f26094721914c9e7f25dc9e589792f0e25f49ef928b12de25c44c58f3f12f61ba428693a9123e248490098150786581c15f94f5130e25d48ef92a6ac0f60948305815af0e4f2c4bc977330293cfe4bc9787024225d426f98071e7e0f0ca96977321394f2eb75897ca12b139c84a53dfa7be0eb44c853dfa7be26040cd897d27be260411893c6a44b25e47cf881b2d2d4f7e1d183b10732272c9ef922512f6261c4be897731be1ff44bc8f250a1a25d48ef93f321e548961e18fa0a7bf0ec44c38399074625f44bb98df0ffa25e4792897502420f0c7d0920d27be453491293cb23bd4f7e4bb91392ac24eb49e5c50d27954a2e9458990a24f4e5490c5303a6060c844bc8641224e6056c03909ca24f4c0c89398151fda0c844bc98072f756056bc3846f2279449e190982512f14c0e4c49303304a637c4bc530393220f34c038641079e25944c9897130ca25e4981909d12ea5e1c8939815227a489404b93df130d449e4c883cd300e19041e48965132641ac2358415224e25fcb0381c72b1649eab03c9910c820f34c03986512f24274bc383cf260625d41e48965132625c480d9607035e448489a921d27ae4f6c7ce9205301a4b9c8a4512793220f34320980730ca25e427394f1110a25dc4c8950d0fd223f49e0550d92f21b84a8656059f3a5be4b0254f1a9e2425c8938f73222158160d99604b04b1bacc124eb3b00e3aca973d43d25cd429e20a8319214d5436a86979d92f21b84bce95ca9c5738ac9668dcb26965c3aab9c9792ae651b2932d8df12f225dc79a87e925b15c0e2809702a7bf262c15f93df04e60bdc93251f189ce0f2c4c4566da43a44d4b36527ba4f60f2c4c4527bb1be25e4273864112ca264cc03897f08a649ec45a909d2c1e16bcb72d63b2dc9543628795ca9e9b637c4bc86e112ee54a4bcec5012d6b5ad44bc541bb00e4aee95d897731be25e420590d9283625dcbce92bb08163d34a869393275a50f43fe96d6aa1b4aecbce97dd28353d36c6f8979130e0bf41db9541276e478479d93932fb95f3634d92cab01f506c4bb98df12f24aec20590d9301d506e4bb98df12f24aec20590d928355ad697b96b4a83725dcc6f89792576102ca0d90752f9a0eb49c991cb275a50f47a696a90fe21ff4aa096b8a8374aecc6f89792836))))) (q (q (q (ReplayFast.packedGroup 6 0x51c41e58988a66325dc4c587f7240a637c4bc8fed0a1a140480d913d12f64cc48929221082643f47eb96f12426264ca3a91f92156237435496fb08094c86c03911b12ee637c4bc917b0e524814bb0949b26423fb4286850b203644f44bd8975224a104c20a97eb215258648e989872d26179c84e532192ee637c4bc980722f65d8488d911d29364c849d693932de24704a0d938b2fb94c86c6f8979300e25dcbdd917b2ec2446c394949b2fd21fa43f887fd292a1fdc9dd8987076255049db91e1262a3d8479d93f11f3e4c849c98fb12d5e4684a07897504e63a64aca97991f3945eea4d897731be25e4c03897112ca262c4c9917b2f764f2cbf487e90fe21ff4a4a93bb130e0ec4aa093b72a52478498a8f6112fe4fc47cf90a71f6248729e5d8df300e25dc8bd939d27965c6c29297c5079626229e5c97731be25e48bd93ad272625c44c5949b12fa4f2cc07938b229a04f40989120b01f601c4be9393301e104c1e1920d229a0f2c981517b92ca264c4b8898b12ee637c4bc911b300e3fb4286897b203645ec4be93cb1ca25b4c0d48413082a59b28bdd8df12f225dc286897b1fda406c9ca85010a1e25944b8898b300e45ec20984152086635c38b94f31e6a3ee48d5897f25ee44c47af9539277146ae4c9822d2355635e4c9911b300e506480098d7240a25fc0d681af1f7d45eec6f897921b225daa4dc97731be25e4835949b12424f2c86c98df12f2601c9ce971b23e248faa4dc97731be25e4c039761293614348bd975b275a5bc4900939d2236447493285ab2fba50047ac9539247d4996c6f8979300e446c84e575b92f21434bf487e90ffa1fdcbad8987131625d41d896932a8216ac932517bb1be25e488d98070d164272a4dd807223625dcc6f89790e5241ac4bd90d9227a486472292211326526cbf487e90fe21ff4a4a87f7130e262c1d897bb2a824eeca94921d214e25faa4dd06b12ee637c4bc980712f64364bb0939d275a5bc4a4d941b28023d648f8923ea93741ac4bb98df12f24364c03898b28e20f2c4c45321876225e44bb969302be25d49c9850b09be4c82b78d39324be17bc0af4f3fa75a43248fc57fd908a210c4cb50fda0d6102c87e56d3822e069c80d56a7931625e441196a6aeb725e44bd851b2eb5410e4c981e303d2410aaa2c979079e54e41e58989103a5512badc97912f616d426f9265a62a4a3a88dc6412ee6601c4bb98df12f2446c932949513225d6c4c587f5130e0ae44c494710a1a142c4bd943712e95d6e4bb911b24ca52544c898df12f2601c15f82bb2836261c4c4897b13e61f9c3f784e70a1a5ae48e554958fee1ff4a4a898aa4cb446c85598df12f225dc320977324ca25ecbad850b12ea0484b4989872da65ff44c8941b2646102c4c58f3f2de15ff6932897b31be25e44bb975b0a1625d40908fed2036446c32597fd05762624a4d8d8b31be25e4273926512f6506c6f4864117325b4c4be951b22f630dcbb989772eb6142c4ba81212d26339c4c3850f183a4d4c5928afb034a25fc62e97052bca5e748b08bbf263e51ac88696d1185a3b6c9c0915f17164e1c9ac8ba126de45147e0905d20b6510c6148c2522064dec9a393751f963f2466d8cf31bf24aa438e8965192a264cc309211228263ba954d11b2ffa0aec932897b2da625f40d2897f31be25e44bb898909ce5d6c287979d0a1625d40908f35283614049548e4b1eb243f483590d8a5531904bb9815f229a4aa492f81e503be594c75856d3a4ca25ecc6f897912ee5d6c285897502423fb480d939531be601c4bc911b0c965b4c15d898909ce55349dc926512f6506c4c8949b1b1637a4320977312ee5d6c285897502425a4c67389870a1e14047f68c1d164a18f43248ee32e8e3cd47dc85551ece157c7b5855d2af635f44bf8c5f24ba4ac40d2913d035e187c30988ab2b3e30d48358bc917665bcc6fc9829082610544c998611f3a114c86f97ef045a3252ba3d26512f65b4ca0d89910c82637c4bc89772eb6142c4ba81210a1e1404bb99703247224047259746aa9b49944bd96d32836264488d82bb13121904c6f897912ee5d6c28589750242143c2808fed2ee6207487a92391202406c72593952e8f057c8a6974703ce1c4ca79549bb1be25e4411949aada749944bd98df12f225dcbad850b12ea04847f697fd1322102c89e57fd93161904932897b31be25e44bb975b0a1625d40908501223642acbb9897128ea5ff4b69575ba4ca25ec88d90ab31be25e44bb863d0c925dccc03939d275a5d6c4be85350a4a5f144c482bb0572262caa6898710424c8c9cf897113215d6e9d6939324ca25ec88d98df12f225dcc03975b131651c44c482b9130e3c944ba8121078e4aa2badc641275a4e4c9ce926512f6446cc6f897912ee5dccc0382bf0576506c4c3898913223c94273919f12ea4edc77c812121ea057c7ac925f2eb641ac9e05265a236637c4bc89770c825dccc03850d24024e7493297751312139ca38919f276e262c77c90f5057e3d644c395bf2586548c83590fb02be497c1d693c0aa4725f49e5952313214b0e320926512fa637c4bc97751312601c4bb850d09ce4edc88d947113160afc4c395bf273a467c77c90f51eb24804bb9974702be049c08c83c30c825dccb305775a4ca25f4c6f897912ee14349ce86412402446cbb998070576) (ReplayFast.packedGroup 6 0x550c1e689772bea4cc41e7869911d2555c47597d92bc623fc7de8f752fa2493c9c9928f01fe262c7b793f72c363e14c0f940108e24bbc76b933d02d15f46940897d12fe5f344bb98652bea39b4aab8657271a550c34c88eb2fb2493c9c988e9079a0f3cc6f89132bc63dd4be88f6f2c36464abe8d2ed03364f1aaf1c97f295a60ecbb992ed278d39b64be897f250239b4c328657271a5f344bb95f52662550c94780ff1322578cbe893932346261c77683cb13113bb62718975033650da8d1d86512ee262c975951912ea0484bee57d1b0ca25f44bf865725025f344bb95f5271a4cc41e780ff13165964be889872c9e42a48d1897d250225fcbe6897730ca57d49ce853501fe262c907908f1cda4e3432b93312a861a641e695e31dda18a42ff83cb131262ec9f651a392fa4e34940897f2f9a619432b89772bea4cc4af198df2ee6176c8d193c6a7db2624256898b0c5262dc2fa879927da59a47948f4527a55f46c32897d12fe195c94097cd12ee57d49c693312fa1578e07f898b12ee4baca655355a6aa578aaa1d8650dc625fa736d281271a25f4736986512ee25fc7f697cd0cae4cc437186992a8659ec1e58988aa8703fc975898aacf703fc4c594cb272659ec3d29542acf70f3c1e5967aa66341ac99853fdb0ca25dcafa80ff13164e748479635273d59ee4c4986512ee57d407f898b273a423cb1a967aafa303fc4c589772aae58ac4c8567bb0ca25dcafa80ff273a423cb3d4e6db0ca25f44bf938d0dc64a04be68977216e195c73695872bea5f444c89557249e23ac9ce9201241e3b7c91c981f30ca23a4aab80ff131625fc37184712d363b5c1e793fd21320f349778621229e0f242f59796a1334e7c7ad9098a7fb0f3cc32897f0dc63bc4aa1879d2d1e4ff431692ed243d550e85583cf03360f34aa197cf0c41607e940897d12fe619437197cd12ee57d4aab939d0cae4e34ac388eb2472480484788e931be03fc8958327131256d4c0f8993033656dca9292ed2d2a4fb48e389872156520abe8d86512fa25fc9c686e325025f344bb86571cda561cafa80ff13164baca65939d211e4804be8912b064e0f341e7967b0c4242ac8d783ad2ee65f3e2f59060afa30f34c32897d12fe4e3437192812f9a25dc85b83cf23223b5cafa86571cda03fc4c592eb2402532cac398df0c42188cbb985eb0c024f1cbe892ed1f764fdc854891327865f3cae88e6503b95ffea3993acb1670c94c595281b1be6302ac3d5f50d3142deafa90b6a71b61942d590a5271a561cc6f8f7112fa61940cd978712fe195cbc793c701fe532c976908f12ee262c9c995f502be4534b8d83b1074616dc50089872faa0f2c8d18989121e23fcc5d92812c3a5ffcc2f538db0ca25f44bf865713220eb49c69473281a39b44bb538da14a066cbc3938d2726532ec3293ad213757d44bb5587b0ca28044be90a50336637c7b8958721364efcc32978712fe195c07f908f12ee262cafa920f249e4e74b8d8edf0b6a25d41e597b71312532ca7f98bb11d643149cf97d90f4e1e647b296fc9ee3066caab93beab0f637c85295871ee2261aac3d0a530ca16d44ba819b2f0e5a4a7b8c19b1ee24bb49e34f719eea3dc4c32897d12fe195cb0e95871cda25daac3d1db07964a2c23889890642561a84dd09b30c939b6afa96a29c873374721581db03a39b40ee54198bca5e9a927d557275946be1908327235e262a938c06524e146764c092ed0e1940ae4be897f037240aaa8fd51f23395816b02897aaf830f0cbe05325a64a2642975c7f725d53ace7598980ab7f57d4adf5727879e5c9abf4c5ab30c95f36c6f8980aebf413cbaf8fd8a87b012c4ba850b12ed445697686f7278d5b464c38ce72da24452ad7d787024225d428584df2b5e4782b13c4b52272589aafac50d2bea25e2a39d473287a262a78bc98b1e2e462a998d6db27f53c5e3f68f16af8f262c3f997c6a4d3262c41d9268adab42849da5837932223e4c1b52db92ee3f1496d87e52e05513617a83a508995e0e4ba85b30e765e0a831c98104624f1aa3bd39328ed61c69c983ad033661c4bee4fd59faa418ca2696d4a64303fcb3a8978a2f73cc479789772e064eb2a4dd11b300e25dcc6f8979293626441d6917b2ec225ec990933120d63bcc9c5907b12ea5f34a3889892fd25edc92794190d36403abdbc19b2f6e5f72bf4c977273a4b2cbf48ea0af9b5d84a4d899122f64cc48358ef312f6446cc0397cd249e5064902939d0d36403e807897ca40b262c4bb98072236637c4bc97cd249e264ca0c92052662526c4c884092ec241ac83d897512f60eb48bd8ef32fd23fdc85e898912fa467c27390010cba524498a897f1f6e447c8da57cda662526c4c898df12f2601c8bd89772ec241ac83d897512f64e2c990819b2fba5a4c9c99201130e472c3f387ef2a725ae27fbd0bd1fee5f344be5331a6425d844bd949b22f64cc44c597bb132225dcb6b819b2fd24de4900938caf77637c4bc93311316601ca4d917b2f76446c88e924f2832264cb2593dea663526c8bd98df300e51c41e58988a643601cbc398df12f2446c84e5761a9362644c6f917b300e506c4c59471079626228bdc99112ee637c4bc850d0a1625ec4ba840b02424362a4dd8df12f2601c88d949b2f0e4272a4dd8df2236601ca4d917b0e525d84990898b2662)) (q (ReplayFast.packedGroup 6 0x555c9ce906b21020f0c2358ebf2d86258c4c992932f0a46d406698f1278242a484692bd07ee0fd4c4992acb1e3264c235843d31e2458ab61d06b2d8624e29ded8df130241ac4498ef7277a555c83991c0a77b0f3432298df13023bdcc3285ab20d60f3c8d293bd278a2584c1b897f2bd225f29ded8df13024ef44c951a5b0ca3fb48d286ef269d3f5681c8fd51b8637049bb83eb248d3e4ea398f92a5d708a4c6f93c6a5bb5cfc2d392dc9def066c77b541ba15223e49e14ef79dee0f2c4c44ef7b1be4f1c9788ef701fe262cc3289772bea506c4be822912fe4bac9e29787236251ccaab87f5130e595c0f697f0a3635e1cc3289772bea4eb49c997dca5d7506c4be8ef701fe262c3d298df258a264c4b392f130ca25dcafa92eb275a46c49c984711dae3b0cc39925f076e53a2a0dcef701fe262c3d298df258a264c4b3897728364bac9fe52f19dee03fc4c598df25e2259c4c9840325894bc6978986512ee3bdc07f898b2bea637c2d593c512fe3d4c3f687e50796262420183ad258a4f1c9f0899325da08a485493eb103242e27a9cef701fe262c7a9939f0f4a38c27a9d86512ee57d49788ef701fe262cb51939d1dfa38c4a7f8f5331755b0e85486a312fa08a4b6152f19dee03fc4c598652e2a261c97889672e62593caab91e329fe38c28f1d8651dee03fc4c59715130e5cc4b278645079a224c1e792f112ce555c8f18977210225d4c5995f5249e46bc76b8f53107a62dc4bf971f1f6241747184fb192ee57d49ce8fb1211e149c7ce897d22d6513490657319dee03fc4c598652e2a261c4bb9731316625d49759080ae633bdc97889772e623ab41e589889d5b25f407f898b12ce1e94b1593fcae630f2c77b80ff25e2262c4b3897713125cc440f8ead31364172756c9771dee03fc4c58823084a4bc48d7846d30ca0f3cafa8fb11f3a5c7c756897f0cc219141e696ed0b565cfc4ba9727251e02649d0573181fe262c4c487a525d6462a8d7c98b12ce6194b8a898712ee11c48be912b064a46bcb9891712ab2262478b96e12c9d4bc677b80ff13166194b8a8987079e637c4c99293258a4bc4783847122fa44ac06d80d1131256d4b2793cf13261074736897d08e20c949aa98652e2a261c4bb908130ca061484491b502ae3912844c5ab2e7e42dc84481af044d3c1e94992f11dee03fc4c598652e2a261c4bb83cf2bea476c229897f1cda1074b27896d2aae493c44983cd273a42048f18975316e16acb9f98b31e0e483c781852d2d8e56048de5731a2560c54b988f16a8373bdc07f898b0f4a259cc3289772bea4ff43f2941b20ba4b2c32d9330a0bb41744c556e1884a5b8277bd8df2f1d42c6c3295f5278e58d485853cfa5d625da82ec7a520b94f16af58a092661534640c881f24724e7285bc97b2e7e42dab70c82f106a1e944b389772bea25f4799865b0a4a472cb7085db0bba16fc2e294d111ca254c4a590b8a7d71e944b389772bea25f478b93eb273e3ce432d852528e61fdc7e293312dc24f142ed85dd0b7e171485494d12542254c472541b8f4a14d4292905db1763c5a912c977211e57d429a9224abff57fc8e553f1abea195c9f8584fa2ae613c82e52c593024a4c9e34ee58a4e3b92bb5d76b12ed48264bd9209135a4b12ae1d5c312f1458e4c0822d278d5836b068f9ead4f261c17e83b72a81564e9d6959323955836b06897aa24b06bc101919106320c447ce56d592f21fc428596d4a833482490c939527ed3b1e0af8ec702d147ee5d08ba31732498c9c3571592ee57d4b2c56c792f657d49478e4f2bd6470cb2788eb2d8d3ad639b8eb49d5f1bbc84e4ee992f21bbcbe24eb591de4a42b1ac98b273a58d48c556bdabea61944bc8fed0a165af275bc7f71c3d4e5e4c98419263a25fc9cb973f8dc61b9cb9f5397a72e264c20c8eb71d6a3ba4205844d28e63abcb8a931d12fe0f2c4c491fb2f0e5064c32912512f23fb4a9c819b2d4e458ca0d56a79fda418c4be971b2b955066bc386890b564804bee51fba72e264c20c8eb71d6a3ba4205844d1d5e5c5498e897f079a0f747de91fb2526066ca0c51fba8e60f2c4c483cf12f254e484e97910c465dcc88d8405277e418c9e390ab06b247ecb53898b12522464491947110464f3c77b93b92cd61b1c950539792f6264c20c931d12fe1b8c75b8eb51dd24e5cbc385b50b56066c0af89752d26261c4bb91f52bea480298ec9931d6e3abc116845325794e5e9cb897b12fe42dc4bb5397932625f4118819b2833526c9e3541ba836262a965d7872596472ca0c8986b07f4eb4c1f91caa7bb195c89357258a165c92aefcf351e5e3fb4bec5337833609a2a5dc9772e3652eaa0cd39328314926a4d8980a55f4e4c95753bda5264ef2b05c15f2c160582bdcd12b2f71505e3319416a36f51cca064e4f92f657d49d455ffabfe4eb2722ce451c9d3e4e22090e2a52708c41168e6ca0fb25dc4be98652bea4e7429b94cb097e261c840897501fe03dc07d907d1cda24e444290b3111a178c2f485dd27ee195c94998b31c623e4ca7f8453045a46dc9249337017e577c20d82f527ba125413e8283272d3e4e4c9897d30ca423c7c990c31076532c4bb95f52e36483c1e68e3131764ff445592912a121df498e85f7221139b6be698df1cda4bb4adb4e6d9cda25f4c32897f0cae4e3494097cd31be) (q (ReplayFast.packedGroup 6 0x591c75a92910efa453aaa5d3e92a96253c4a29624a5e34bc49499560a5e3637cadb53bdb1be5e3cc6f906931be325c1e68bc9277a264485292f126620f241e1908f12fa4414c3280ff13160eb474b9715130e503417d96a128d625dcb1590812786108c7d098591fa6412c7ec903b2bea55249ce93ad097612b472e8bb1177e455c617927f186e457c9b19371171637e46f5841d206e4d144c983cb1a2a262485483cf08e2476c6748d8915f65fa46e592ed04ae08a40f8897f18ba2b94b9f935926864c149698ba3288a2eec9728c2b22064d1c8e48e632a0a3abcb9b8b27269a4b54613937b26ea4844ad4883d1e0614aca0498bb231642ac3bc840527ca544475a8f9eaa0b4ef44c890a501fe262cc32933112ee57d4b1585eb275956a62fa89932b525a3ca82883b20aa58ea731c97f2e7e17ac314563ba81240e44648dc09cbb4ef44c890a525e20f0c1e493c312fa108c7d0841d13260f2c4c490a9281a0bec1e7847123b603fc4c583cd2fd23974b1d8e631cd639a495c8293225a4bb412b8209080a25fcb9f86290c46504431d84d51e06265c986883b281144b64be93c7225a5a74a89973f3159423ec328977214a03fc4c593bd13224bc4998962b210225d4b8a8987075a503417d83c927863a5c23898df211e41a4c3295f5273a14dc1e5898901fe4a4c12b81f3132639b4b1a971f242a080c8558f9d28fa47a42025331a14a066c85293bd13225fa4c3289772bea4f144bf83cd20d64cc4a0b840701fe262cb8a898731be4b149e38993045225f432d9271019a4e84a3982f5299642044ba8e3129a251f48588fb908b65f641e793d91d6a4a44b72877d0bd6189a9d0d271019a637c64b90a52fd261944bb95f5278a317c4bf93c7045230d495d906b2db64e2c593950728d63b6c4be975f24c62e2c57d9267270247ec5e0984f1852440c9a391c9266208aca0b80ff13165c54674898701f603dc23593d9274233cc66d92472a0605dc89053a1879a2f2495d93bd13224294c6f92c5132603dc07f92f12fd261944bb95f5278a41acb6d938b164e25fc9e38229186a325c4be926315f603ec4c5971524ce372c6fc8deb206e4d146c483ad130e33a42038c5f2a0e08acad4946b1db62e2c9c091fb2ebe40ec616915f26b24b4c5e0984f1852440c9a391c923764cc432d9271019a505c23593d9274240e41e58d1513124a549a9916126e25114c6a905725da343c9bf94491b1e3ea49be8d0919fe52747198fc5248e177c7ea9403080a150c85590b0a7430f2c68a98d51b8254740bb924719b633cc687937f1fa949c69de98651322429497880ff13160eb493891bb31be325cbf489772bea4f1462f897f278e08a461a92bb079a41acb6d938b164e541ca358edb12fa5d7c9318b8b15f6499c9c091fb1782613c6149103268e4724b8a8ce926a645849b88bc9207630b48af935925a65114998865b1bf237ac9629037268a264cad4822b282e101c20489871b1203ec07b8dcb08d60f2c4c48d152742081c90a8bb11d3e2eec9728c2526f64dd4908949720723704af883f53152503c4ba988526ad4e861e58d151312325c9a98c5f12fe4f1c1148c3522c24dc4593950728d63b6c4be975f207630b48af935925a651145c59267270247ec5e0984f1852440c9a391c931aa415c4c595a9045636246e593a127b2389c9238cdb19e6343c9bf8fd51b82101481c90ab289242c46c787e50fda527c7d44fd5a6a645849b894451d923fc489096e71cba39ac5dd92e5184a4dec9ba921119ae63bc6778d0b1faa4db496492d5269a40d4c03c04b02d549c6c6f90a5277a264497897e930ca25dcafa93c512fe4f1c114906b2db64e2c4be93310cb64b1407f898b132608ac1d683c3282e101c2049715130e03dca3982f52a92420490a8975274238c485890ab080a11ac9ec8ff102d649c4c5e53bdb1be4ef4852898b01fe5e3a9ded3bd1fce601cbc79865277a3f9cc0383cd0b5626041e780cf12ee57d4aab896313264a4c8da91832e6d46d6c32897f08a611c48da94172d45555e1e793bd1fce601c1e698651302555c840897500d226241e489772bea493c25d84ad273a033c07f85ab29fe3c24b61888d110a17a4a849737221225fcb7290b3132e20ec4c9929308a65092859c5f70be642cab61d3bd1fce601c4c0955730ca25dcafa939d210225d40348989079e0f341e483c3249e16acb61847123b6460cb9b897f08a6264c83e8ffcad8761942d596a3278a505cb61897eb00f0f3cc3283cd300e4a629ded0a5277a11c4c6f93371326114cb758e6ca66f4ef499b83cd08e26194aab80ff131638c48c189772bea4e7492791db079e258ca7f8f09107662dc4bf907d1ffb17bc0cd8ffd25d625f283ed86512ee57d492780ff1316555c4b194ff10764e7478483cf316e25fc0cd907ca30725dcc3295f52aae628283ec0ff131620bc4b1986512ee57d4c6f9557278e4bb4114925712fa252cbec88eb20f94cdebf4933723063abc74783ff31be4efa99bc3cb13124ef41e697e908e2476c1e79865266e460c8d292ed2526264c4b18eaf275e08344bf92dd2e6e5cfc91598750c524a7c816948d26113abe7579864a77b637c9de98f11302066c9df58f1b0ca16ac4c080ff12ee262cafa98812d4617bcc32898112ee57d49e2897f282e03fc4c59715130e) (ReplayFast.packedGroup 6 0x458489584711dae4cb4b2793c328e6261c75d957125da61ce346868523c24584be696611e8219ec4bb93ad30e647fc89c920d232555c6a3997d92ae13f9e23c932d28e65f649ef5791a2fe3c6c4c886850d1a1a2c8358993079a5e4420c841b083a25f47f39661225611c41e784770c425dcc9954fe79fce4d5caf8898912ea45f422784512df20f547d09645023660747ce89871f6a597c4bb898b0fea48949ce57919e36264483583ad278545fe4bf917f2ee61a14345909ca2ff3c6c4c886850d1a41ac8bf94732f22262c9bc82fd2f4625dc9d68987073a589abc8c6850d1a51c41e58988af4751ccb3f82f32f720bf48438471130e06bc22c9519267a5e8c4ba517f9e3641acb6b4f1b9e36248447588e90d0a1a34345949b22fe47c4b3091e1079e0f347b09791033625fc98897de9e37526c4c0517fa0d61a343429865124223ac345949b22fe264c8f883cb2cc247841e7909d079a2624927819b0c463bac78d8977273a4eb4bec8edf2d7214ac777897d132e4c44bd5911512fd45fe835868d29361a148a9897f079626249ab95cb22fe5bac4be517f8d1a5c6a8a9d15322fe262cb6ad4711311619694595392cc1432e09089752be25e1c1d693c303365b34865898712ee262485c9180abff57fcc32576baed66192852d0a52da95c96b929864a107420c8fd56a7ad4e6192774d0a51dd148968529224ab874294ae1517ba2f6619296dd2db30c95e0ebc19864a87b50f4c325791af226192aa2d0a52a895f1685297c4ab5f4294ad79864ae075c0cc324ffd89ce6192a9cd53930c9454e8a99864a3e347c4c3256b5a14a5ad279dcf3b30c95b26b649864aaf755ecc325825b04a61929d9d3b330c94e1e8419386a08f420c8234edba1063b6abb6d76d30c95a66b4c9864b0bb6174c3250d9a1b26192a3fd47f30c93c262739864a8e34294a38523fa14a48fac08d81130c9572e85295caa1434284c32513ba14a44ea9dbd0a5276d5e06bc09864aeff5dfcc3257bfaf7e6192b5cd0a52d715b2eb659864aa9f4294aa756bfad7e6192abfd0a52afd5a5e8529696aceb59d4c3254ffacea6192b3cd0a52cf15796af29864ab47568cc325547aa8e6192855d0a52a9d5506aa09864a7174e2cc3252f3a5e6619297bd2f730c9427684e9864a33f42948cf515ba14a456a8a8d15130c93bc626c98649cb71344c3256a3904a6192a03d0a5280d43d687a9864a7df42949f7524f903a61929abc4e730c9580640d9864adeb208cc325009a0126192af8c4df30c957762879864aadf27dcc3258cd8dca6192ac7c50930c94ef62809864a173142cc3251bb8a36619277bc6ef30c9633e2ad9864aebf154cc3255078ae661928b0c55f30c95f362ab98649ee315d4c3251e1a14a4782b30d0a5276d4ed685293b4abf757ec4bd50f392ee48e48e55127a24e25eac1fc977097e60fab54d6a927594bc69ce92f12541462eb5e95f5081625eac20d7d912f961cec328977097e3ceac03c3b7300d4806bec9201200a61cc4be55eba59657aa84ad865131222bc84a50c9b0ca22bc27397369ecb3d94864532ba2364f1ac2bd06312f960860cd9820a2834504c2b898aa0b7416cb829144a36f057c90093f3236d5056a39844d265a0edca0a4ef99dfe3be4a7b52f1a8e641ac85489112659637ec3289770fee59d2adfd1631325420e8528b24b0cb25e4852d0a530ca420c4c3897707962624adf83cb1312637cc3295f503364bc44c9978f01fe4cacc209201131612fc3cf918b1032207cbec83c9078625f48799660a10725dc841947331be3dc4b6b846f2106637c7b889912f1e4cac6748c9728e65b5c95d935301fe262cbe6973f18be41a44bf8229186a45849b8897d30ca1bbc593950728d63b6cbaf8afb24ce4e0482391fb1782633cc278c2f22be4d6496994451852440c9a391c91dee0f2c4c492ed0fda1f941d891bb215242e4a4e8a011a2a372c2038df925e240dc6f593452bea066c4c993bd07862e64ac798cd270e55bc612937b26ea4844aee90391b8257c4b7a960127264d5c4ba5083a1060f2c4c4508392ee6194afa83b103364bc44c99083249e5a8c4c5918b2256206440f93bd2fb2057c0b0897d1cb604f489056a3b1be03fcbc7524f92ee6194841924f2d46637c1d88ef101fe5e3a778d8652bea4eb477890ab273a066c97889931316258c3d283cd0f3253fc784906125e2264cc3295f5275a4e7476f85ab1ffa6284b47897ea49f5a8c4bb98df30ca57d41d8819b25e2264c77b90692f1e0f2c97680ff273a493c4c4908313163b7c4b183cd2f824e7ca7f963d24d23bc4784882f20c216ac9de98a12102177c2f78315064a41f4b4789752a2a25144bf88eb0452479ab51c97731be6194afa83b103364bc44c989911dee5e3c07f9083275a0f2c4c483c32d46593cbe0918b215610148308ec9277a4204890831501b2036c4ba9643317a5b62be0d8df2f1e03fc4c5912b1032207c9de97d92f8225f2b51c9912f1e03fc4c598652bea4e740cd92f113265f34b5190fb2e7e3bf4858897ea1f73bdc855906108de4ef2be6d8652db641acafa97cd132241ec72790fb12ea16acbdb568fae7e5a3cc765515a5e2264cc328939215223e44be9515278a08a484991c3034a4fea9e2d2f11326262c9f4883d24d24e7cc32897f278a5cfcb4793a92a96)))) (q (q (ReplayFast.packedGroup 6 0x4fbea4d96eaa0b741ac8a9556f93225c04a004f919f22598289cd139009e261a9f9d5f5280d6046c0893f2a80f501cab793b49e633cc41e58988ab875cfcae15161a93608a49e34f31a9363cd479c90f526ae3cc48b0897f20b64c428b0d1612e7e4fba82dd49b03362602798cf3112fe25dc85c95f512ea25ec0d2812128893cc67988f351e723aca904d0b92bea48244ba5781af0e5e0275bc98b12da3adabbfcf351e723cc475953ff88162642accd0b912ea5c0c9de95dd12f63fb48c581211322406cb1894f311ee077cacc93feaf67195cbd9977ead6b5e1c4bb973f26ae4fc47b08fed2bba4ef4b5a8f351202416c2eb961e9ec35c6cae5523fa9364f1a83ad075251d4fc6b9f85350a4a572caee8eb2a16f3bdcbb995f5216e4fc430c92cb0a6a48fac2bd77330ad5b6e4bb95f52db63d848c655a3879e568a76bc97713223d86b6d91f12bea3bdca4d8fe303364f1c97697b923c26194b3084711ec23cec76b83cb13125a8c85d979130ba25f4a9692aea1774bb4afa931b045242ecc2050e3ade2438a7c8cf6123c15e464bf98cd12ee57d41e685ab0d3247c48f086c7079e583aac3d5872f2241ac9c58976af230f2c4c483cd1dee54e41e7960f2f2225fc7c886c712ee57d48cf4f91ab0e3bdc2d592e32bea25dabc8c3cb13120f3477b9539079e583cbc88f910d9a46fa7c8cef70b56561c7c892e32bea25da7c8cf91213651cc7a4899321c63a2cb4d83c9132223a41e695391dee0f3cb0796e511d60f2c2d5909d0c76190cac394170cee493c17b91df130d493e4c49661249e609c89d9426b04f264cc13931b045225f48a889772e6a170c2e28f97215a5ff4a044e8b879254e41e68ef7079e583c84d899111d25b944758f9122560d5c2368e8b253608a44be97850cae4282bc2cef72b0e16ac97195f512ed4286a0b867721415e467c89539079e0f3477b8453045a11c41ab929aab0f0f342d58ef71f2251cc84d8f4929363f8c87193c123e2264c85483cf0792583c0cd906312fa25dcac39791282e25fcbc2931d24054156721905531de5274b378ccf199a3e7c3a88fa2ab0f561c4bb51bf92ee57d48cf4f91a93626027a4d09b132225dcafa94731dee16ac7a492e3079a619c7c893ac9e930f342d5909b132225dcafa8ef71fc61a64a3998671f224eb2bd9cfe30d3151167f695f520354d769ae94452f66337a79fd2f723c15aa6b5e96a8a1e725dc8798f3f1e925c0a9b3d10326ce30d4613951b237d511ea238976a5e73fb497492f30c414fa6b9f976a9d675cfc9ab96b4af4b5e94759898b111a22144bb87f727d217bcb6593ad2dde4b6c8fc897b218643dc8628f6513264fd41e498df0816484c83f897f21da5cfca08967725da5beca9f507f932608b483f53f58bde41acc6fc98b12ee1fdcb6598df12ea4eb47f695d8af4b262cb7a83cb13113d664bb93ad23f23d64b815671ace25e92a78d3572e7e53c2adec5ef2d7a4eb27cecf9d2df256f296dc7f122f55dae4c5976b25b5587eb0f8a0b27e9587eb0f86b8a5b7261c4bb98df12ea1fdc09092db0bd6179484e52dba5b64eb48ad8fed26ae51fc4c4576b92ee262cc6f89750fee12fc44b976b2cb251bc8bd96ef22c258048ad8fed0a5e14a472d8ef124c25d840cd96bd0242462c9e3906b22ce587c97694b1040a60eca0e85af0c2217c2930c98b0b824984b349706af23195cbc89586a0b725dcaee92392e061fa48fc55759fda587c929d3bd2bba53ca865c991075a4f0c86588e311b6494aa66d72512e946568ca8980a99f25dc4bd93f12bea23acb8d92f72a72478283fc45320fd45068a094cf132561866e59861299a1224aba536fa6de416a8ddc97b0b6a46ec9d455b78d8e47827c9d06b1f25619e9ab83cb131146fe9c391bea14342849f753f7a24e48640f193f6a137426c9bc50758d7a478293bd47124ed61764bb95f52e3661727f1d79112ed541ea838fe2af235e44342907530ce4bb4a4d95b6b0cf1a14c33949b0d164f1cbb9909caf5b41acbd6928b13124d5cb3058678d0a5e4483a9867132223ac346906b1e82476c98d897f1ebe4a2ca0351db932241d48ed897f045a4c3c92b894b1325476e4c890751ebe467c1e589889ebf4584be692f72ce623dc4c94f418d0a5e4483a9867132223ac474868d0cf641ac7a0897f1ebe08c44c991db2262587492892f71efe594a8edd1db251659849ab917d131144064bf916122013d7e4bf897d254248e429a985d1ebe5a5a7a0c6852f2241d4346867b045225f495085250a6a3ba41e58988b0cf54e4c3383cd0d0a5e44346867b0d1659847a0912b23c242a483a91912d360f3c310977322364f1c97692fb08ee5b24bcd931112fd619e1e686852f2241d4346868b20d654e4b30912b2322476c1e786212ee6446c9e3897721e2619c9ce50f1a1e248fac33d47330cd41d64c0911b20e9387e70f898a9d6f262cb7a8eb6af375e6c9505791af22260478d8991304a5efabc8d5392f2245fc342868d0d1647841e78ebb222a1b0c0c2969c9d7741ac78d8ebb28e65b5a75dcebb215241ac345868d0d0a3c6c4c897912cc23d048bf91e122c244ac2388fe71dae5d7cc67928b273a4eb4b648edf2fc650241e583c9033642744c498731dde51c44c3930d217e262a75dd06b0d1a1a1478d89912f2259847a0917f23c2) (q (ReplayFast.packedGroup 6 0x30b420491bb1d5651c46c598571bd640dc0cd8df9268a4d4c68a83ad192e5794b8296991e7e4e045df897d186e411c8ab951b22c2457c5d08c29270e31749b193592a42440c8a2937125a648449a392d526ba472496498d519ba390c9b68d0f25665c5c9bf8d0b26fa3ea46c78e2b1b1a4b44bac8d052da234047ef877b03da464c8c3816727265e029e1c9772eee526c4c0819b278625f4835840b22c660ca9e1d49b2dd546ee4bb977720d6526c4c0898b0816462c8dd5777a93626044bb977712f6615c1d693c303365aa49c983c32c155dde77b897723165ddc4c5947107962622bbbd8572eee261c4bb96d728e60f0ca6689772bea526c4c09857075a4f0c0cd91871da262f48db5857b0ae4924afa8976a493492420598571fda5b04aec8974ad83615c85c8976a493615c4bd95f512ed615ec2b898b24925bd4b605249a4923f844ba897b200e4e54c2b898b2766258ca4d8981033641a409097c725da261ca1b98073102077c2ef95baa7e74cf4afd4fe1abe259e44bf924912f6615c4c593b312c6526c4c0819b22c2458c7f05249b0ae262c77b9471079626229d9d3b330ae262cb7a83cb13114ece9d9897b1dee615c4c5897724921fdc8c593f3276e4e748dd9857124623aca8353b3b0ae262ca4d8981276624ac4b6939727be0f0c99e97dd12ee4e4c8c593aca7bf4ecc9ef949b1302102c4c9985729fe61ac9f4897eb0d7526c4c0899308a608b40d6986aa9ff615c4c594ff12ea25dc80396bf1dee16ac8a997b312fd4f7e20593df13254ece4c993b329362604c2b954f22c6418c4bf897d2e7e5daaaa7d49b033626029d9d85727665f1c4c353b3a9360f3c9d9977322c625fcb9f943712ea553c4bb53b3a9362604c2b819b22c65f1c4bf89872e7e4ecca1989772a9e25d2a7fc9770fee53fa8ddc97b1dee46ec80493a912ea5e1c0cd97dd265244e4b655833ad3225fab06d60d12fd615ec2b8976a0db25d4a07906d272660cac2bd85712f6526c4c0840b259624a449597e72ee6238c9df93c725da61c49bc93212d7e25d49ca920912fe47c41e589892efe47e492981e1264547e68fc93f11eae25f417e83ab03c21132904d85712f6526c4c0840b2d7e4e54aee93bd278e4bb490481af29e63ee4843967eb0e3526c4c0987123164eb2bf3d2cb1256615c4bd949b13025f9c8c5819b275a568cc38973f12c225fc8ca8992afcf462c9bcd2cb1256526c9bc98c0a6474c8cbf389870756113279fd73f1e7d59fec2b897b200e06b4205967f2242400c98b500792f6102c803967cacff59fc4bd91252df242129bcd37930ae25eca4d898108164c84aa493ad23be25d4b1f898713120afc1d5940f089a468474f8ecf04e64644b9f897f2cfe3e728c8c97b2f7251c48c893bb22423a9cb0252cbb0ae25ec8c583ad259625fcb5c9631ae7e51ccb8096310fe2550479f56b9b0ae25ec965897f2e7e5ae4b4d949b1302462cbb193ad3142237cc3852cba93626040cd919526223f82b5cd85712f6526c4c0918b2d365ae4bb193ad0bde568ab5cd49b1302462c1d6819b28e65c04b1887f12a825ae4965909cab474e4cad197dcaec70eb4c2b897b293626040cd918b081624e49d690a926465d8ab4dd49b1302462cbdc9069124a5a6c9ce91f121e1615e77b9857293624944c089772bea4eb49c990052f1e4274bc397dcaf1f25dcafa98572f1e2494a4d89811fc623acbb9954712fe42dc4be8f312d4e54644ba83c324015a9ec2b90051fc625dcaa3897f216e25f4bb995f5124a4eb49c9939d124623ac474906b1dee261cb5382fd076e5e9c8f09661089a5e1c862841d25c641d43648f86aa8f5dccc2b892512ee57d4a4d8981273a3bdc49188eb2f5a4f1c1e790bb21e20f2caa396a6a00b5e3cc2b892512ee57d4a4d8981273a3bdcbdc892311d623a4835909b200a261c83d97730c8a49dc85f83ab30ce0f2422691e1203243144c991d908e141eec2b89252f1e526c4c090050b563bdc1e696a7079e1882bc7d49b2f1d615e4bb98572db63bdc9c58e4f20f65e1c4ba98112fb9615ea4d8980a193526c8648f6130ad428eb8196c0ad9b066c4c896cd2145572eae58976ac1b25ecc66960c9fc325f40cd83cd29364f1c97689770816462c1d6899328363f84a03961f22564a2c8f0925121de3bdcb9f8f5b23220f244bf83cf0796080c4c4967d2dea5a8cbc38121022e262c8c089751fea261cb6690bf2fb2249446d88d521a2547a7f0c40b12fa0eb44c9941b0336526c9e392ed12ee462c7b68fe12646261cbd48975024250dc2ef957728064fdc29a8ef72f8a0f2c4c457a9875a25dc8c5840b033625f41e6949b278e4bb44c9941b1eda3f84bd49787096212ac25995f12646261c9c98f710336526c9e392ed2ade4a2c78283cf0c453c168778f051dd63c8a7b8c19b08160eb47b883cb07862624b05844d282a4f0c17e963d1d6e41827f0c9771fc25aa2ab7d6bd2cc1587e9ab83cb13114edeafa93b6a31b5e1ca4d8981033625ec2da89752d26261c9f7868711d65cfcc0897dd02be497c8c6961f2ade25f448092f72a7247828c6d06b2e7e533c9ef53ef92ee5a649f7897cac1b1fa4b0655cbae360f2cb8189889eaf3d5cb8150e3a1c64eb2b81d77f2e7e5c0cae5557fae7e57c4abf55cba6ae572ab0fd49b2dd55836afa87f12c19) (ReplayFast.packedGroup 6 0x54344c38e57277d543615f949b2b1e0f2c4c4950d079a47c4947958727de190c2d5863b1dee23ac4748fe312ee57d4bd6905b2f724b8c7c891e12cc24eecac98eff21ea0f3c1e494a9095a1fa447b971b0c464e74b728eeb1e2a14ac4cb902b0cde518ca33870f0c164674bc9558f879623ac4bf89891fc63bdc94785ab2b1e3acc9f789772bea1fa4c50550d9fc63bdc94785ab2b1e4fbc47589771d6657d43f498a09caf395c951558fab1e54329f7d3ef1dee4272774cef712ee57d4bdc53ef8b564a3aadcd8572b713bce6f498571bd55c963fe97249e734a8c60e96db18355ddea4d8c96a547526c4c0528fa51e4a8ca4d97771e7225ec4bb95f5130226440cd8ef72a72478477986751dfe4fbc4bf9161079625f44c4971b1dd13bce79c897b1dee25dcafa977713224a3c9518ef3231a416c4bf528fa546526cbbb8f3912f625dcafa89811dee4a3c7279539132223aca0b89772bea3bdc7c891e11dfe59cc7cf87e92e364e744be8ee52c6654040989120a5473ce44bd89772546454477b8e4ea2a34a8cbbb949b1e7245444c855b7879e54e4adb8622a2a325ec4bb95f5130245444bf98cd251e0f2c4c48ffd233e1b1c1e697c2a2a325ec4bb95f5033645844be971b12f623acafa8ef722a247c47c852a393263ce44bd9777293626040cd9787254625f479886750cfe526c4c0819b22c225fcbbb8f3912f63cc483589772bea619488a91312bfe0f0c95752a39e7225ec951867f299e0f2c4c454cf9e725ddc4c8949b1302533c4bf897b11d625dcafa819b1e123e4485d93c6a5475ddc79c897b1dee25dc4c8897b2bea5c6c95183cb13123c2487a96609e6325ec4c889772bea3cc487191612c193ce679c83cb13113ce679c811d0246048408b978729362604ae5898b2eee26440cd951d1326465489a897f12ee5cfc4ba95f1033642e48c0898707620afc8648404aa3b3ce409089752be2045cbc3949b1302572c4c597771322066c4bb90b92302261c1d882bf278e4bb4a8e897f2622465498d897d2e3655dc87a93b51eda101483091211d964e4cbff906c9edb2644b8d89611eda52ec7cf916920de3d1446e83cb212955dea4d8981033654744bf931112fa3ce4090897512ee42e49e3977713224c6c97697872be246044c383b102463fbcabb9531078649b2a8ed49b1302572c4c5819b1e720474090897512ee42e49e392ed2f0e57c41e78df915f6048c08b951d17925ddc76b8c1d26a6362c6f48991192e2e64af2973f2e0a5cdcae196792e0656bca3586231ec23f94be696a3221a23dc76d86cd12fa30dc61691412702413c62e951b20c64d6c8af9047270e2efc81b937126b22e849b7914522ae4d14969952118564d9c96a935d24224d1c96491c926da635466e97172072372c4b0900c9e733ce44be8fed026204f48904fed9fda572c4c5949b1302066c79c897d262225fcbbb899112ee54bcb2b8167229a497c9c993ab1eae0f2c4c44f39a9362604ae5898b03364f1c97689771fda5ddc76b89912e363ce4b18897f263653ec7639701292a261c1d896932cae619c1e5840512ea0f0c1e489891fe253b499394eb21ea449c749846b21493b1ea4d89812b96262c0cd97771fda58c44bf919513263b5c9d690e3272641ac76395fb224158c64bb89912e365c0c1e58988aa5f5c04a979630a9f7526cae5898b1302066c79c89772eee26447f6971b278e4bb476b91952636264ca7d8961130e0ec4b49986702be25d49c993ad2976435c7b688d529fa501c992925921ea3df27f6cfed293626040cd95cb131625dc85c89752d26261c90b897f2e7e5ddc4c895dd277a3b5c80d9395278e4bb489e899320c65514a79513d9fda526c4c097772b96262c76b913d0826066c4bb90b912ea5a4c4c3921712fe5cfcaee93bd20364e549e392ed13224404a7983c32d11485ea4d89810336572c4c589772eee26443fe8ed7227a41ac80d9395278e4bb49889195263625f490d89932782485c44584132faa059a79cc977277a3ce479997771322526c4c0819b2fb248e4b8091cb28ee261aae5d5cb2dea0f2c4c455cbab9655fc4be949b1302066c988897f2e7e42ac4ba96eb2a7259e2b75c1212eee2644abf897d29362604b75899312c6066c9e392ed1e623fb48b3939503be4534c08959912ed42ae8558976ab9755fc4be949b1302066c988897f2e7e572c0908975215625daae5d57f12fa526c4c0819b262225fc7f1906b227a3fb48f89678aaff55fca4d89810336572c8b189932eee0f3c1e5953913125bd499e958912ea04847ff533d879626241e1957f2eee2644a4d89810336572c8b1899312c663044c3933d022e58f475e9393287a4eb299ed777293626040cd8ffeac7b5bd44c3963d0762526c4c0819b267a05447699061281e0d7470f557faeee26443fb8976ab9725fcbbb899112ee572c4ba90b92e3655faae5d49b12fe25dcbbb89911302066c9e387f702423ffc4c990632b955946b7a83cb13113ffe4c8896312ee3ffcb2896f120d643649d655cb92ee4bb41e595cb13125dfcaba5777879625dcbbb949b1302066c4c493570816462c4bd8ef71f225984b51906912fe45844be92392bd541a6a4d90692eee26041e6906b2786264c4c492bb17922e6457d840b12f63bdc4bb918b26ae3e44b3096a3288e410476d904f2076))) (q (ReplayFast.packedGroup 5 0x57d44c356d7a51e5b5c83593ff271560564bb981512f6563c9c5928eb02b526c95198152db64efc94791f12622615c0cd9163278e264c976931b2be256e48bd925f111a1784ab5940b2832101475f9510b0af4a8c9df928f23e2224cc2b931b25dd4c46a4d92a312fa066c98851f1a54647c44be82291e7947c6a4d92a323e2066c9e352efa9364a8c0cd93c6a3e34a8c8f892ef12ee60549df928f25da08b4114931b132630d44b08df92be245ec8ef9445272a53dc90d85410bc24f028efd2a3302a4a3c0cd95f10826362c8ef8987057e11ac2379267277651cc7c996f12759499ea4d8afb12ee499c8209815251e498c5c5971b2af64e0484191df130e0f2c4c4970330ce0ec415f8ce931820d3cbbb906ca2f725dc3f8917b0bde4f02836d06d1fd25852bbbd7772546317cc0a8f3915f625dc9339041079a4a3c9318fd91782613c614910329722f2481d8c2d26a6457c9b198d326ba066c1e58d1513120ec415f84052db63b2c74c91212dce3ecc0d68ff317764b94612937b26ea4844779804b2df2608475497489de73bcc4bb89752f0612cc7f7914130c157c6a4d92a3318225dcbc3812102b2056c4ba83cb2be242e4b92932113124934a3994952ce246828f8d49b254625dcc0a928f2db65af479e822d2636264c4b0819b31820f2c8f8898923be261c15f83b1080a4fcc7668ecb2a925e1c090906d12ea51cc9905549a5464bb4b5e93f702d61764aa4947320d94fce1e193f322413cf6a4d92a303364f1a9dfd2a303364efa836cfe920d94efea4d92a312ee41acb5e98152db645848b193c712fa264c976931b2e364efc79e89210ffa261c77c940722564a2c23890ef08b23d6c7cf923923ce4bc492a912712ee045c0908975206243047f78fbb2a613be677c8992a77f526c9519815278e4c6c97693bf254625dc83596bd275a5b6c94793210bbe25d40909418b02b4a3c4c58977302a470497797a4b02b526c951898b12ee605483592ef2b7a500498d819b278d60564c587f712ed47064c587f725de470277ccef930294bbea4d92ef12c656faa05d49b2546264c47c819b22c24f1c976940b21ae43cc2ef91e6b0af615c8e95401b0ae50028e0d85723814f06c2b93c0a0ab0eb44c85141a2824152a0cd41912f556de1e695b6adbf5b7c4c85363aeee4d8c9b85041a0823b6ac69d77731a552e6bbb94b8a13757d44c3928f2b1e2644835976d1316426cb6b55f5a51e563c4c88ef720d60eac4bb940d2bea561c4c583cb2da9563e77b958f13165944a9c93b712ed563eac78ef720d647c4774899327de59449db89769dd3114c7748470a7df526c94793ef2ee6) (q (ReplayFast.packedGroup 4 0x5dfc1e58988aeff5b3483583cf2efe4d5cbc385ab13fe4bca9abd77f079a4d5cb66973f20d64274bb993c729365c0c9ca92ed03c6264c29a96bf120e467cb3086b9216a3ceabbfd6cd079a5cfc1e793572c1e1804bbf906b25d24274bb993c72e064bb479b8f2f0a6a4e54b9594f32542178485a90a91eaa3d2cb279800a72b41ac9ca96bf2b6d4ba62d5909725d24f74a3995df2e054bcebbf93572e7e4bcc90c81e91ec260fc8d453dd8b8a5e1c9ee92192e325ad49965719ae3214d4b8156cdad9a25fa835d28f20d64e2c9ff83cf2d9a25fcb9f83cd295a4a8c9e094f10bd6428c79a8f58a9e30f3c947906b27164ffcb66897f2e7e0f34a5692a3278253c41e58988a9e30f34a7888fd2e054a8e947906b27164ffcb66897f0fd20f2cb818988a1475b34851897ea95b223444285e70bda52b2b6dd6db2545432e86592a2a937526c83152eda5da4a8a9e3d49b278d42d69ab90b50bb6175c31056cda5465b344bb91612db64154835938b251d4156b66916120aa6054a069587251d4156c0a9054ad9b4a8cc0a897b27fe45844bb90552d9a5aa28b0d49b254660544c5819b22c2458c4be899329364a8c4bb928f03364f1c97690552dae5db4a3993ff2d5259d4a0d85df0bca17ac4ba812127ee3bdc84e576da51e25dc4bd938b2eda) (ReplayFast.packedGroup 2 0x977251e5b344bd909b27155b36b66906b2efe25f4b0783cb2a720f0c1e489892d7a5c0cb9f967928e24a2c4c596db0fd26282b6dd6db2ee6526c91f92ed2dbe3e840d390cb2431583ea9c83cd2d9a5cfc1e7977f12fa41acb0786210c025e1c2d5909724323ef40d39120aeff)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010020010000000120022000000000001100020001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010020010000000120022000000000001100020001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010020010000000120022000000000001100020001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 56, 60, 109, 113, 125, 128, 160, 173, 184, 252] 0x1000000000000000010020010000000120022000000000001100020001000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

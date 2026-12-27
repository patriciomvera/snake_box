import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3745e87d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdb5af24a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c2374688cd)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x106e06262)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11221404805)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xc458123c)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11f63746c)) (leaf 0x1e23b468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a24446885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1288a0)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb8d6a2d2)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1358ba)) (leaf 0x10e1e9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfadee3da)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd259d244)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x12ce52278)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 5 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 31 6 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 51 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 9 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x14621441803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdf5b736c)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1338b6)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13225c0c817)) (.fork (leaf 0x1422744d895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xf5de4258)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcbd90240)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13b846)) (leaf 0x1f23dc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x64048)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa213424811) (leaf 0xeadce252)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x118e2a26c)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2b44e88d)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1005f925e)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0xd65a5348)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13165b4b4)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 7 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1021f43c871) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xdd5b324a)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x119882)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x10960b414)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf35df258)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc8589310)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x12363f272)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x42004)) (.fork (leaf 0x1a22c44888f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xe7dc8250)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xbbd70238)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11562326a)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1021e438869)) (.fork (leaf 0x1c22844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xfcdf23e2)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xd45a1340)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x12f65727a)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 32 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 3 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3105208c11021441004) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb65652c8)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x10e615428)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1021c420831)) (.fork (leaf 0x1ba2744a81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf85e925a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xcf597242)) (leaf 0x1fa2f45d83d)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x129e4c496)) (leaf 0x1f23dc6c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2644a885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xeddd4254)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x138840)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4588ad)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x103e00260)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd8daa352)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1346614c0)) (leaf 0x1fa3ec768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 34 6 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 17 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 11 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1021fc3c871) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdc5b124a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023fc708df)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x132834)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf1ddc256)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc6585308)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12163b272)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023e4788c1)) (.fork (leaf 0x15a2344280d) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11c808)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11462126a)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c2d853)) (.fork (leaf 0x1c22844e899) (leaf 0x158880))) (.fork (.fork (leaf 0x10315d) (leaf 0xfbdf03de)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x123816)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x12de54278)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 18 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(prev h 21 5 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x18a25444885) (leaf 0x144858))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xb45612c0)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x10d613424)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x820f41081d)) (.fork (leaf 0x1422744a81d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf75e725a)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xcd593242)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x128e4a492)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x7f07e)) (.fork (leaf 0x13a25449885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xec5d1254)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xbfd7823a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x11ae2e26e)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec4e89b)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x101dfc260)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd7da834e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x13365f4bc)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 20 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 17 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 11 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x12621c42883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xde5b524c)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x10a60d418)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1a624c29813)) (.fork (leaf 0x1762744d81b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf45e13c0)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x108177) (leaf 0x125643274)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5d03a)) (.fork (leaf 0x1a62cc4a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe8dca252)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10a16f) (leaf 0x116e2626c)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a25446885)) (.fork (leaf 0x1c629c528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfe5f525e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xd55a3344)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x1306594b0)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 33 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 2 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x2023fc708c1)) (.fork (leaf 0x13623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xb7567236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x110e1a268)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1021fc2083f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb3d4)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd0d9a244)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c8c8)) (leaf 0x1f23d45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x10a20c02803)) (.fork (leaf 0x13a25442815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12b8a6)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc2d7e23c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x11e635468)) (leaf 0x3dc3c0778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23d45c8b5)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x105603262)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xd9dac356)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce)) (leaf 0x1fa3d4768dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 31 4 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3e871) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xdbdb024a)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023e4708d9)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x107607262)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x11e21c07807)) (.fork (leaf 0x16e25c49817) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db256)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xc4d82302)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x11fe3846e)) (leaf 0x1e234458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023f4708c1)) (.fork (leaf 0x19a27446885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xb9d6c2d6)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x113e2026a)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xfb5ef3dc)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd2d9e244)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x12d653278)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 24 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 21 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 9 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 35 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x12a23442883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xb3d60234)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12266)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153876))) (.fork (.fork (leaf 0x109159) (leaf 0x12d8aa)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x17a1041e83b) (leaf 0x121892)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x128649276)) (leaf 0x1f23dc5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x73)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12a824)) (leaf 0x10d1d3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xbed7623a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1378be)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1722d44c895)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1308b0)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd75a7248)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13e8cc)) (leaf 0x3f43f87d8f21d43685d07a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 1 1 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 11 2 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1021f438841) (leaf 0x142854))) (.fork (.fork (leaf 0x109147) (leaf 0x12681c)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x109e0c416)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x19e23c2780f)) (.fork (leaf 0x13a26c4981b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf3de03be)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x120890)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x105177) (leaf 0x13a8c4)) (leaf 0x1fa3d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5a034)) (.fork (leaf 0x1a625c4a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xbc571238)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x13683c)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1021fc3886f)) (.fork (leaf 0x1c230450891) (leaf 0x2b9))) (.fork (.fork (leaf 0x10615f) (leaf 0x12f8ae)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xd4da2342)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x12fe584ae)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 3 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x12e23c44887) (leaf 0x1458da))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe25bd24e)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11b806)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x10fe18268)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf8dea25a)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x122894)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12a64d498)) (leaf 0x2023e47a879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2744a885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb215429845) (leaf 0xeedd63aa)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xc1d7c23c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11de34270)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1318b2)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xd95ab354)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x134e624c2)) (leaf 0x1fa3ec6e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1021fc38841) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae12423807) (leaf 0xdcdb224a)) (leaf 0x1aa31442845))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023f47c8f5)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x108e0a412)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a819) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf25dd3b8)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc758730c)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12263d272)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023e4708c1)) (.fork (leaf 0x15a2744680d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xbad6e238)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x114e2226a)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x1c23045089d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfc5f13e0)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd3da0246)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x13d84a)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 25 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x3105209411822042804) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe0dba372)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xb55632c4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10de14426)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1c628c31823)) (.fork (leaf 0x1ba2744a88d) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf7de825a)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xce595242)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12964b494)) (leaf 0x1f23dc7a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a25449885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xecdd23a2)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11be3026e)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x102dfe260)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd85a9350)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x133e604be)) (leaf 0x1fa3ec7a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 34 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 11 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x12622c42883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdedb636a)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ae0e41a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1322540c815)) (.fork (leaf 0x17626c4981b) (leaf 0x152874))) (.fork (.fork (leaf 0xf216424819) (leaf 0xf55e3258)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcad8e240)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x126645274)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x43)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe9dcc252)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x117e2826c)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19a31446885)) (.fork (leaf 0x1c62cc538a3) (leaf 0x63e))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xff5f725e)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x130e5a4b2)) (leaf 0x1fa3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 13 3 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 33 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 22 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023f47c8e1)) (.fork (leaf 0x19626c4788b) (leaf 0x14685c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb8569236)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x111e1c268)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19231c24847)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfa5ed25c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd1d9c244)) (leaf 0x1822f45683d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12c651278)) (leaf 0x1f23a46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5209404805)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf05d9256)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc3d8023c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11ee3646a)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c2364688c9)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x105e04262)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12589a)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13766727e)) (leaf 0x1fa3d46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 86, 30] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 5 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 31 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x140850))) (.fork (.fork (leaf 0xca13422805) (leaf 0xdb5af35c)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b46e8cd)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x106e0640a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x9a11406805)) (.fork (leaf 0x1ae2644b817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf0dda3b2)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xc4581300)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x11fe38270)) (leaf 0x1e23a468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x2023f4788c1)) (.fork (leaf 0x15a27446885) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe55c3250)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xb956b2d4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11361f26a)) (leaf 0x1161e9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe21b42884d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfb5ef25c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x12ce524a2)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 24 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 18 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 31 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 3 (by decide))⟩,(bitC h 51 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(prev h 35 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x10ea1b) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdfdb824c)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11a884)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10c611266)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14226410819)) (.fork (leaf 0x1422744d88d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x12d82a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x121812)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13b8c6)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x6604c)) (.fork (leaf 0x1a62cc49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeb5cf252)) (leaf 0x3a43c86d0d61a834c61092))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbe57523a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x13783e)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1422744c895)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xda19431825) (leaf 0x130830)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x124898)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x13e84c)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 7 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1021f43c841) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x107147) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb0559232)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x109e0c264)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xf3de0258)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120810)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x104177) (leaf 0x13a844)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x4e01c)) (.fork (leaf 0x340580a012223044010) (leaf 0x148860))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe7dc838e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbbd702de)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x10416f) (leaf 0x115623444)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1021f43886d)) (.fork (leaf 0x1c230450899) (leaf 0x2b7))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x12f82e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xd4da2246)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x12fe5827a)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 0 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x14585a))) (.fork (.fork (leaf 0x10714b) (leaf 0xe1dbc24e)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb6d662ca)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x134838)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf85e93d0)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x122814)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12a64d276)) (leaf 0x1f23dc6c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xee5d5254)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x11e88c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1388c0)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b45e8ad)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x131832)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd95ab248)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x134e6227c)) (leaf 0x1fa3ec7687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 20 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 34 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 17 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1021fc3c841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x2023e4788e9)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xd219424829) (leaf 0x108e0a264)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b22844c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf1ddc3b6)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc6d8630a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x121e3c272)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023e478881)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe6dc6250)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x11c888)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x114621440)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1ca38c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x158900))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfc5f125c)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x123896)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x12de544a6)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x18a25446885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xb4d622c2)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x10de14266)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf75e73cc)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x17a1f41e81d) (leaf 0xcdd94242)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x12964b276)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16a2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xecdd2254)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc057923a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x11b62f26e)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23745089d)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1025fd260)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x133e6027c)) (leaf 0x1161fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 20 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [14, 62, 94] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 37 5 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x14621c42883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdedb624c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb255d2b8)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x10ae0e264)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x420740c815)) (.fork (leaf 0x1b62744d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf4de2258)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x10a177) (leaf 0x125e44274)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x60040)) (.fork (leaf 0x1a626c4b893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe95cb252)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x11762726c)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x15a29446885)) (.fork (leaf 0x1c62ac538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x130e5a27a)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 33 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15623c45883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb7d68236)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x11161b268)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xa213424845)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12e82c)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd159b244)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12be50278)) (leaf 0x2023e45c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x3205404805)) (.fork (leaf 0x1aa2d44e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xefdd8256)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc357f2fc)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x11ee36270)) (leaf 0x1101ef)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23dc5c8b7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105603404)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12581a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x136e6627e)) (leaf 0x1fa3d47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1021fc3e841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422805) (leaf 0xdbdb035e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6e8db)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10760740c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0xb21240c809)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf15db3b4)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc5d84306)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x139842)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023e4788e1)) (.fork (leaf 0x19a2b446885) (leaf 0x14785e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4386)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d2d8)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x113e2043e)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1c23045089f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xfbdf025c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d6534a4)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 2 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 35 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x18a25442883) (leaf 0x146685286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xb4561234)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10d613266)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf6de625a)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xccd92242)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x128e4a276)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf3)) (.fork (leaf 0x16a2644a893) (leaf 0x14b866))) (.fork (.fork (leaf 0xe214424811) (leaf 0x12a8a4)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x11a62d26e)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17a2d44e895)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1015fb260)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd7da8248)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x13365f27c)) (leaf 0x10f1fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 26 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 2 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1021e438841) (leaf 0x1428d4))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12689c)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb155b2b4)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10a60d264)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3205c0a813)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf45e1258)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc958b240)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x124e42274)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x5b036)) (.fork (leaf 0x1a626c4a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1298a2)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1368bc)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231444885)) (.fork (leaf 0x1c230450821) (leaf 0x2bb))) (.fork (.fork (leaf 0x10815f) (leaf 0xfddf425e)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x13065927a)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 33 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023fc788e1)) (.fork (leaf 0x19224444885) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11b886)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x110619268)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x820fc1e83b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea3d2)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd0599244)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13c848)) (leaf 0x1f23d46c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1201c02803)) (.fork (leaf 0x1aa2744a885) (leaf 0x14d86a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12b826)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xc257d23c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11e635270)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x104e02262)) (leaf 0x1c2374688a1))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x13f84e)) (leaf 0x2023f47687d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 27 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 20 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 9 2 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 5 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 2 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x2022043f871) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xce12423807) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x119802)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10960b264)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12223c0880f)) (.fork (leaf 0x1722844c819) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12c8a8)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc7d8830e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x122e3e272)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x2023c4708c1)) (.fork (leaf 0x1622844888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe75c738c)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xbb56f238)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x114e22442)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d638c35863)) (.fork (leaf 0x1822844e821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xfcdf225c)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xd45a1246)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13d8ca)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 25 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x3105209411821441004) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12781e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xb5d642c6)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10e615266)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe21a418829)) (.fork (leaf 0x13a2544681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf7de83ce)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xced96242)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x129e4c276)) (leaf 0x1f23dc74879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16a2744c895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xed5d3254)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11c63126e)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f4588ad)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1035ff260)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x13466127c)) (leaf 0x1fa3ec7a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(prev h 1 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 20 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 34 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x14622c42883) (leaf 0x143856))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdf5b724c)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb355f2bc)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x133836)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf55e33c4)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x126e46274)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xc3)) (.fork (leaf 0x1a626c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea5cd252)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11862926c)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x16a2944a885)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xffdf825e)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xd65a5246)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x13165b27a)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x15a23445885) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x128820)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb85692d0)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13583a)) (leaf 0x3d03c0748e61c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe21a428849)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfadee25c)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd1d9c336)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x104a07) (leaf 0x12c6514a0)) (leaf 0x1f23645c879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x9211404805)) (.fork (leaf 0x16e2644b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf05d93b0)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11f637270)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23a46c8c9)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x106605262)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdadae24a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x137e6827e)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ee5178e49146139fe73f8e791cfa28ac5168a15142e39ec4de89dd19ce2834740c9fb114e27f2673cce713e539ee50b8a151366227c4da4e7d9cf239f44e14e799cf239bc4d64e799cf233bc4ce4e799cea39e44c64e7f9ce239fa73ace711cea25ea738ce711ce6259a738ce711c8639b44a889531292252c49d8927124222044914e7f9cfe39d473c8e7d1cde33bc5098ce713e628444fe89fb12f626344ce89ad138627744de89bf136626d44d5899b131625e44b8897301ba12944294ce79cfa39c47398e751cf233bc7378d9d19ce39dc4e0895113b6259c4fa897b13ae26344de899d135939f673e8e6f135d39f673e8cef133d39f673c8e7d131d39e673a8e7912fd39d673a8e7312d139d67388e7512ad39c67218e711279390e49a8e43126d39de73b89e29cff39fc7378cef1cfa39e47398e7513ee27e44f18d9d13b6339c4e089af133e263c4bf896912aa39de4a488891295339e4f189b3113a26d26cec9e3139222844e54e7f9cfe39e473e8e6f19de39cc73889df13c227244e58d9d12d225fc4c7899f135e27044e189b3135a26744c6897b12ce339c49e895101422522673c93519ce24da6cece751ce225544ab894b127a367449b4e7f9cfe39bc6778e7d1cf239cc73a8e711cda27144e389b3135e267c4c7897d12fe25c44b4895512ae252449f80131242249a73cce731cf225aa739c95f1c8a258273fce6f1cfe26c2737c9a31c9e269273fccef1cfe2682677c9931c8e265273fce7d1cfe264273ece7d1cf226044c1897112d6257c67789609cff39fc73e89849cff39fc737896e9cff39fc739895c9cff39fc73b89469cff39fc73d89329cff336c66c891e9cfb39bc73c896c9cdf39cc737895a9ce739dc73989449cef39ec73b89309cf7336466b891c9cf339bc73a89589cdf39cc73789429ce739dc739892e9cef335c66a891a9ceb39bc73889409cdf39cc737892c9ce7335466989189ce339bc736892a9cdf334c66889169cdb334466789149cd339a464d4e6b993239a64328c969cbf397c5c84e679cbe2e3a732ce5f1719398e72f8b8a9cc32e2472fc85d170d397600488cf0015396e00488cd0015396600488cb0015395e00288c9000d395600288c7000d394e00288c5000d394600488ad0015393e0028899000d393600088950005392e00088930005392600088910005391e000888f00053916000888b0005390e000888500053906433885f10e938fe432885d10e538f642f886710e138ee42e886510dd38e63a8800a9c6f1d3c0054e358e9a002a719c74b001538c63a4800a9c5f1d1c0054e2d8e8a002a715c72b001538a6394800a9c4f1c9c0054e258e4a002a711c72300153886390800a9c3f1c7c0054e1d8e3a002a70dc7190015386638b800a9c2f1c540054e158e26002a709c71100153846005870f0011383e005870d00113836005870b0011382e00587090011382600587070011381e35a80069c0b1acc0034e038d62001a700c6af000d37fe35680069bfb1aac0034dfb8d52001a6fcc6a7000d37de34080069beb19fc0034df38cfa001a6f8c67b000d37be33c80069bdb19dc0034deb8cea001a6f4c673000d379e33780069bcb19b40034de38cd6001a6f0c669000d377e33380069bbb198c0034ddb800e19840024dd9800e197c0024dd7800e19740024dd5800e196c0024dd38c8a000a6e8c6430005373e32080029b9b18fc0014dcb8a4a000a6e4c5230005371e271800a9b8b13840054dc389be002a6e0c4dd001536fe26d800a9b7b13640054dbb898a000a6dcc4c3000536de23180069b6b11840034db388be001a6d8c45d000d36be22d80069b5b11640034dab88ae001a6d4c455000d369e22880029b4b113c0014da3887a000a6d0c43b0005367e21c80029b3b10d40014d9b865200226ccc3270011365e19280089b2b0c8c0044d93864200226c8c31f0011363e18e80089b1b0bdc0044d8b85ea00226c4c2f30011361e17880089b0b0bbc0044d8385da00226c0c2eb001135fe17380089afb0b940044d7b85c600226bcc2e1001135de00482df001535d600482dd001535ce00482db001535c615980049adf0ac40024d6d855e00126b5c2ad000935a615580049acf0aa40024d65854e00126b1c28f0009358614680049abf0a2c0024d5d851200126adc2870009356614280049aaf0a0c0024d5584fe00126a9c27d0009354613d80049a9f09e40024d4d84ee00126a5c2750009352613980049a8f001413880069a8b001413780069a87001413680069a83001413580069a7f095c0004d3d84aa000269dc253000134e612880009a6f093c0004d35849a0002699c24b000134c60b480009a5f059c0004d2d82ca0002695c163000134a609380089a4f04940044d2582460022691c1210011348608f80089a3f04740044d1d8236002268dc1190011346608080009a2f03fc0004d1581fa0002689c0fb0001344607c80009a1f01cc0024d0d80e20012685c06f0009342603680049a0f01ac0024d0580ce0002681c065000134060008063000533fe0008061000533f6000805f000533ee028800099f3013c0004cf7809a000267ac04b000133ce024800099e3011c0004cef808a0002676c043000133ae020800099d300fc0004ce780520002672c0270001338e012800099c3008c0004cdf8042) (q (ReplayFast.packedGroup 6 0x21a4416878b10ae1e6c79e87c70f921a1c7968e191e893cf6434882d0f16215c3cd8f3d0e661f3434b86871e5a21847a284f71e930c5c7a44f3d9cb221a4416878b10ae1e6c79e87cd0e721cdc70c8f3510c23d1401d88690296053468d8d8b1d1a38fc41088271b1e380436e836d04be09a443186c90df638b47998e3d0aaa11cc14e811701553d1642b85351e8a15b279ec8690f16215c3cd86970d0e3cb44308535061a15b47a284f71e9300ec0a54f358f161ce439b8e171c261ef41ba836f10c2230c13488630d921bec31c8e851c5a200c1f2844b088e214c4288113006e3cd40754e2d8b8a16dc429811303c53cc679581b1035a06bc79788b71e6205c47164f2d90d220b43488f2c9bbb1da419c88629c5b0c3c71688691bba1f447a48e41105a1e2c42b879b1e7a14d46f68f3709de3d2c34887cc9e971cc4430803b029537b6434882d0f16215c3cd8e3d1bda1f3470e8e231e7e20826f6c86910ae37b46f485691c52208279bc85710d238b47a48e41105a1e2c3cd86910f9a1cc4430878b00763cdc2e185549e6f11cc23d8853053a043479b4f399b2636641ba4f3d90d220b43c588570f3615bc2b68e2909f6388c41081530f9a37cc2778f451c7a170c6f085609e9321a43c588570f3614cc2b78dbd1e9137767168869105a1e2c42b879b104a209c6ee88631e7a39042998f390ade15b46de8df31e8a3d2c18c83170f9a1a5c4304f4b82a6053443e88510b86158423e86d91c793d262e1855c9e7b1dbc3b9830f1e8f0dd4461836e9bbb20b43c588570f3637747a3856f0a6639043b78773061e0dd43b48f3c9e8f215c3c58e291c8214cc6de85c30ab93d166d485610b8a16dc429810d03c537763c58857120637e43688ddd1e7e20047148e410a6636f42b685611e8737cc7a0cda91c7938b6434882d0f16215c3cd87cf104e1db47168771061e0dd41b788c310c6170c364880e9e7f215c2b785690a6a37cc71e4ddd8f161b244064f319e5e21a4416878b10ae1e6c3e387c91e6205c46ee4f3d8b86203a6eec869105a215c3cd88271bba209279dc6d91c79377647f8861007623fc430831b1c3a37a442b879b0296053468d8f391c8239743b687710e7e0dd43a08d7b084638fc33281430d221b646ee85350add3ce642b853309f215ba798c8570f361e2c41687c70f9223fc43087d11e620a7c18d803b1e6e073c086814b10a613bc34886870b8a38f429a846b0ac13cde3c580ab02e23cd60f185b702963cce74784ef0aa93cc642b86950d1a38f429a847f0ad93cbe434882d0f16215c3cd81d3082e1f1c3e488ff10c221a441688570f361a7c34e86910d0e3cbc41286d91c7a14d42b68485007602b2797c8570fa238f429a856d090a00ec0564f2d9c7a1b643e888249e5716042bb885b035a215a794c1ad037e3aba793c1e5116e078a792c6d90d7a1c02791c7a50f3a215c1c788689e430b1416086fb1e3f19244314f1d8896218a78dc4ed09ce390278cc78b10153c5e15086fc9e2b1334429805b00f603aa789c3b50fc221a2788c8690f9e20c44138e2d10153c3e42c87db093e1662786c69f0d3a1a5c0558f0b80762182784c40110d13c1e1ff88689e0b193474c829110c13c0e23885549e03215c09f81909dff216c08785f09dfb17c442d4efb8f8e242c3e24ef98442218277bcccd19b939367268c009deb39345ff4ef39c9a2ff2778ce4d17f5339e6738ae09ddf339c56f4eed99ce2b72775cce715b53ba66738ad89dcf339c56b4e7f9cfe29d2741ce8314c13b967418a5e9dc73a0c52e4ee19d06296a76fce8314b139ee73d8a3a9dbb39ec51c4edb9cf628da76cce7b14693b5e73d8a329cfb39f45144ed59cfa289a73cce7914153b4e73c8a089ceb39d44ea4ed19cea274a748ce9113713b3e74889b69cdf39bc4d44ecd9cde269a677ccef13313b2e67789969ce339c44c44e8b9d1625da764ce8b12e939ce73989649d8f39cc4b14e439c8624ea762ce43127139b673689289d8739b44934ec1999e244a75fc8670fc9377642f88671bb93af642f86329d7721941c84eb990ba08c275bc85d04213ad66f186b91c793ace37d86fd1bc6241c71e4eb190a2005443b80169d5f17d442d4ead803e2142755c5311d4e3aa61c388569d4f14c429e8ea58322215a751c1ad03213a862c0878b0f913a7e2c18e9d8f161f0274dc79b0f853a66430864b0ca6218c74bc1f3042d3a5636685c710053a4e3e988069d1b0cfc1a28e3e9c9b2fdc7268bf899cf2b4c7258ad49cfb39e45078e7d19cd39e673a8e791d1939f673c8e7d13b939d67488e75137539e673a8e79137d3a464d989b51d1f01fc429847901062142746c9d913de27c46ce89d29ceb39d473789aa9ceb39d4677899a9ceb39c473a898a9ce33a2c73889789d1725c44b98e859d0a11344294e8580ba11244284e7f9d0639fc5314e8394aa394452b4e7f9cfe39f473c8a51147e3a2474189f313b627744e489bd013e26ca741ce7b1cfe39c473a8cef1cf239bc5288e8914a628ec7438a27141a3a0c4bc898b1d0a266c4d589be9d13290451f88a313c53a1e5208a3f142a22ac50b4e859ce239d46778e6f148228fc5068a0f13f627f44f789d91d0625e44c5899b135626ec4d989b501ae12844294e8393fa27ec5208a3f12e225cc06c84a310a539fe73d8e7f1479) (ReplayFast.packedGroup 6 0x1552860cf2f10b142fe08684eb10a200dc03d80aaa17b06cc4344ea39d46215a85dcdb51c7942e637f84b50972380c7c450b7835a06c443488570f3620926dfcdbf1c8142d643483b310b142ce3448f5e9b6336b47c54daf9b5e36c47c550b18a62157a80dc64b203607cc43150af8926125c71e4ed5836a177c42b4e7d90c60adc8268ec38446089c4354d719ace35c40794e6d9aca35b40794e89822613444294e7b90aa157c47c85569ce706a40d58fd29d1713f428e4e87899a13440f14e779cee27aa73fce7f1d073a0c7438e751d2239bc6778e711d1639cc721894f129239ec5268a3f1da2028c4e44e879d0e39e473d8a4d1d1227aa743ce7b149e3b745268e87144539de73b8d9d1da227b273bce771c86253c7398e8b1ce233bc7378e911b3a273a721ce431cda3b04488890f1d86248443c89229cf739ec73e8ed313fa27ec76a8a15114e285a856cae302ea2b92855d0ab10b22d542d88b56a1572d5482e8b56a15342a442c90ab10b62d940d88b62a15342a44348b650bba2d8a855cb65207e2d8a854cb65207a2d8a853cc151ca6305a852d0a510c61b2461f50a5a14a214c61f82c31879429661f86d71879428e62f8e5918c14286638906d18dd427e63b8e5d18f1426e65a8cb7213642763ee8858a13732dc8078cb4a13332743c68c9ea12f32947918ca6a12b38fc7c782fd06dd424e7c78f08a1232e4c2ff8b94a11f2e845d1861b0c2221b2846c78b0f8d422e00e800f001a21aa844c15502960c1c82050878066052a842c091012e21aa841c7a30f8d4206820814ca0ff15b442b501190a63a142238fed00f62142801c0332006357c808507d8a6e05f442b507b8abe215283cccc5198d41de30a860f1f8d410e2989042a0eb067442c5073841e21aa838c139028638fa833d06710d141be1b88d8106d941b6189873d10c141ae2168850a0d306bc0d681b110d2215c833c79b20c1419610c887f1df1418e7398e8aa0c3209c434505f9726182c5ca505d834a16f442d5053a0a6414282dc47f090238f282cc3bb1c75415e4148868a0ab1e643e3505390c6237431e50518c76218a81dc82310d140fe81f903aa09f193437d504d90c6090c44182489e3b0cd419b8f1d0a29412e297852b03d14126808809b0159411e06180cd1c75411634e8f230f8d410e42b85c90ae615ba820c13f026a38fa808d0030156225c808503f837e173442c503d8372071c42d903b8ba2215a81cc7971c8140de0478079016940d63e9882d1e3140ce41d87caa063210c3af88029eff034c7bf8e3aa05f1bfc6f486fa99db218c11f8ced049140b609d813d10d540ae2cf90298b9617ca813c8572002064404b813b10d54096236853b0aad408e42980ed113603ba810c8510866235c217501f90a6016c076501d90ae05f40c8501b8c96194c80cc23f10c5405e25f8852a02b0a6c71d501380f240460408e3aa01f1f541de8868a01b0904431500b81ea214a804cd491ff1401e42b90010a7a05f442c50058d4a3fba801c0ad10f602c2800c18f10ad3ffe2e785cb10ae21640be818e9ffb14c429b8ffb833621627fcc863040208fa7dcce8500b63ee44314ff783e608fa7fac86903660e1c7834ff38d1e1a1471e4ff190a612ec46c84b89fdf1cec3e04fed81d6214a7f5c8630ea638dc31e4fe980fa01dc71d4e099c1e38241a58fdb10d13f9e0d981ad036a21a442c87d3104d3f9614e82a110c219343154fe3842e21827f0c6fb0dfa1b1c36e8e3c9fbf063442b4fdd89a213347934fdb8ee21dcc7204fd988963f5e3b385149fab1934328836c9fa7216c4278fd18a5617c27e7c4d1099a079a7e6c6fb12121c0a7e5c52d1f930c3c0a64fc78a4e14a44364fc584be0db27e1c857038e3eb27e0c5030b353efe0dc81af1f1614c442c4fbd8e7a05327ddcf8f06e93ee63b0852b0a293ede0b8831502993ed6094812b1f1d3ece3ab85030a2d35e60a68d7905fa38fa7d8c78b107a1f027d7c29f10c13eb60c588569d3720cc74d4fab803221427aac5c10f161b547aa4fa19f42308a7cfcf9f18d53ea67d08c249f4f3e846134fa59f3e31b27d1c8530d7a125c25c4fa1983e39546104f9f98ce396c6344f378a063cda7cec155115e053a7cdc1b310ae06cc0d781b910b214c42b64f5d9eba30da7cccf5d18713e5e7ae8c3a9f2b321c1a58c889f27134426480b49f2339641744f8f86820cec71f4f8d8b9617d27c5c59910b13e26235847b1c793e1e0c988569f0b394c1be82809f07145428f8e331e6d3e0610f88609eff126406a88589efb0ddc45783709ef7216c266884d0be13de6430831104be3dde10e88609eeb192437d4f73893e38f27b8c861043622fc10f4f6f843621827b6c299052638ea7b5c5a10b9217d27b4cefb0f82387c3998e409ecf16cc1d983bd0ece20fc78c4f6590b620d47b1c5cf0be9355e4348d571ab60ffa74ec83f1d393d8628d88ed0a313d7e35d86c51c793d766198e5718693d6e3ca88549eb306cc0f64f578d923d563b388029ea71b7c71e4f518d821b4c71e4f4f825204d40aa4f4d90aa1e2c2c1855a9e9720944344f3789fa39026f6c8550b5214c42ae4e2d8a6216942ae4f3580ae014c4354f3190661a743e34f2f835e06b445b81b11e563cbc7984f458296053468d8f2d9b1638fa79ec6930d1638f2797cf2f02e2))) (q (ReplayFast.packedGroup 6 0x2f7c8884ec7976a2f22764cbb3179143de5da8bca9cbf397c5cf50e3a1c62e7a87ed0fd21ed43ce87e90f29f4f3e9c8794cef960e2c6a872cb0516353b765828b1c99cf2ae467350a59572429273fce7f15413b4e7698edc9cf339e48725063a0c6279a738ce7113cd437673890dc9d9b330c6634ec592423b12737c9231d89436e49090da9d9f248c86d50a3a146320a878d0f118a13a468788c4ca14f429c6254e719ce2273a73ace711ce9418e7389062a1bf32cc86f4ee79962437a84dccaf213539a664a8e689cd7324c73550e998b243a2877cc0d21dd39365fa8e4ca2232fcc7264ef597e23bd2887cbef1de93bce5f68ef2a20b2fac7794ef197d23bc2881cbe71de1397e5c28e5ea1c72e0c72f4e679702399a854cb7f1ccd39965be8e64a20f2dec7324e6396f2398a87acb771cc539865ba8e60a1ef2d4c87b50f396a243da87ccb4f21f143865a690f8a1f72d2c87d4fa1969243ea884cb4722113ea65a29108a1572d0c85550fd966243f27d3cb2f21f943fe59690fe9ebb2cac87f5101965244027cccb272201442e592910aa21b2c8c8864ecb961a3b2c57b4f979d962bea673cacf19cd42965688ce69ddf2b3477750ed95963bba776cac91dd943ae5638eec9dd72b147754ee995863baa7cfcf9f1dd142b655f8ee89d973b2c8564f9f95823b2e7658aa69f4b2aac765cecb1521428654a8ecb9d9629ea873ca7f1d973b2c5344ee19d9629b2772ca4b1dc93b8e5248ee2a13f427c7704edf948a3b82765cecb1dbd427e7658a469dbb289476e50e594463b7276dca211db53b6650f8edaa133426476c4ed794363b62765cecb1dad426650e8ecb9d9627fa73bcecb140539d673a8e769da33b4473b4ecb9d96279286ec9e91d973b2c4e650639d962742721ce4320c53bde6648ef6a12f332c77b4ec5921e3b1286dc9111d8939a673490da9cd739ac84b4e699cd24372735ce6b213143a687490e4a147428c84f50e9a1d2439a851d0a3214143a68748fa4a147428c7cf50e998ba43a2851cc5b214543be87790eaa1e343c487650a7a14e4292877d0ef1f2d43c68788f98a14f429c7ae50efa1de30c2878d0f1185d429e8538c2ca1df43bc7d350f1a1e23ea2853d0a71f4143be60990eea1e3304487850a7981e429a87bd0f721c143e687c90f2a1f743ec87a5109a212441a855d0ab2151339e67390e29ddf3bbc8814eed9dda4412775ceeb221d3ba67749110a15b42b455e8ee69dbf290c76f4ed794323b5a738ce711d213b2e7658ece9ce339c47374ecb9d963b32738ce7119dd3b2e76589871d9225347634ec59d8a3b04492500fa01e427282ed05d0b62216285cd0b910a5433e0bf90cea1a713c48694fe19e4a3f826bccd7902a940462259010a19311bc86450b7835e42da812d02510a940ae815885aa06316ec8184fffa07e3ffa7b5cf6b10b538b671688549d33193474c51a59d1e02128d1d06d0e7d3c5626b8f149cdb39b44294d719ae2214a8d0ce570569467e7278074a33b067c42c519b833221628ccc19710b1465e0c48856a32b0fec43451938b3a21628c8c5f310b5463e2ca8858a31b165c42c518b848a218a8c4c82110d1461e25d8852a30b006c4285183802e21428c0c56910ad45fe2cd8858a2fb156442a517b8ace215a8bcc57110ad45de2b78856a2eb15ac42b51738aba21528b8c55b10a945be25b8852a2db395c35b516b9ca213928b4ce4f08c9459e72a8682a2cb18b443051639c92040a8b0c3fd10d1457e1fc8868a2bb100c4344ebb9e463aea8adc63d10c545663188860a2af396438d4e479c8e01a28aac1e510b5454e0f5885aa2a307a442d514f83c6216a8a6c1e710b5452e25c8852a29312d44295147897a214a8a2c43310a1450e2188850a283155c42a513f8aaa215289ec0f110a544ee0798852a273090c43151379ca60a0289ac24910c544ce1238862a2630074428512f802a2142896ce4708a544ae3178860a25318ac4304e298c52218271ace351c513a1e3668e870df5449e42d85b5099a17ca892c63910c5448e32687869e27403c7898858a24320f43c58802a23f023c04d8e3aa23b394c338511b90c20a7474bc25f006a3a5a88cc1ad036621643e98868a17741f42ab4dbf8eee1dd44364e299c5236fa6efc4b5202e377c6fe90baa22f0c3c0a54e4b9c9605aa88ac8411d29444e29890069c87390c4a750ada15a2b9a888d0ad15d1443e8568aeaa21b2ccc59a510b96662cda855d0ab16b144268558b5aa15342a45b35107a1522da2853d0a7183142968528c40a147428c63150a1a14231ca84fd09f18f5426684c8ca0a12f425c654509ba13632e2882d0ad15d9440e8568aeea2032ccc59c50ff96662cea87ecb33167943ee8558b5ca1f342ac5af50f7a1562d8287ad0a916d543ce8548b6ca1e3429c60d50efa14e3072876d0a5188543ae8528c44a1d3428c63250e7a14231d2872d09f18f9438e8568af0a1c342a45b750dfa13632ea741ce8314e5437684c8ca2a1b7425c6554e7f9cfe2a3286cc52b0a5a0db286bc50709fe390286ac8552186155423e8e3c9a630db41ba825b1a6221aa869c6050eb61c6a868c41f083621b2867c8590136060c866d0470335432e42982b9019a03c2864ce8f08ea02ac863c03310a137a64348de91bd62092862c07b0155430e42a855d1b5a) (q (ReplayFast.packedGroup 6 0x216c92c81b3117206bc42b885910aa1e2c2bb85310b5237b48b8880911be1f6c42884ef02e200cc8a7814b022e043483692430f814aa67f18d851c7d496695086cf10b621a442a878b1e5e2164953c7d30b522022931c8630c92498a950d2a1254e496491a8868a4b321547aa88630f16171c42d9283022e04343668e951012496c3b592790fa221648c391491d0a110c28988511cf641f46da8ffb24b2395471e8691223a48941029018a46b216c0b89234a54f4a8442d8853021a4a0a947d28f254b016c951c4eb10a143067bf84951caa38f2950d2a10f162152869ce5921a5445639687a10f914a8642d817125421d7c88a914f081a21a494988591e5e2152950c85b2522171c74a86cd1eae1dac928886310ae4a84206886910aa496c86052a182e24a7443086971d0e3f54836929f8f8223ec3e5529d86223f12911c31124454a6e428844324da45bc8108db31c7a4a66301911ca52f00ec7b680aaa52b098c01c8e469dab015402c886aa523216c0b88853021a453c206886925223b5494988591e5e2152949c5ad0fa6202a833cc470dc6312276ac40d10d2215c76a88f30ec62154797857710b214c48335269805e3edc67180b4a523216c88c928d11e62024479885b036621a40d68859036a446442986c50d764a4403d885510a213ac8129268a5231b14429810d0ec623cc0d98869035a21640da91191e1a44f493d8fe70f963d2c70e8f3b25023cdc2a2917e9b233644899528f9d0a145288ac75f021a4454429528da23206b440585ad10b14a2e8df8ebea5133cdc2a1917ea0cf215c42c88690fa61e6c833917f1c6a45da943cf3b1e9549e63669278a50b1ec4922528390b6454c458914ca5031d543b18e40a4ff3cdc8c6527d8f2e1f2a93dc8590b5a1e643cb8f5f1e6e12748c652798fa2495a93bced510d1499627d9264a4eb218c12d83731a7644d2939c7991ebd49c61669162a4df2f3c1148bcca4db11a423b8e3ca4d70b2c8d04d3390c6495469988bb20194986434849324c242ba934d2611c79499e53c907114ed499627c8e40a4c717f4892525788d611ec92b8f88a4c33cec3cc8f4aa4bf192434b86faa4bb48843438e3c9a67218c89c901903de495267cd00d203233e4699886aa4b716bc3e98808a4b3125424d8f7f1ca638f492bc6871ab1495604b80911d86447a6f4c8690f3237a43e3525390a638f48578469202d494688c81ad101216bc42c524f90d206bc42c524d8d2e413a925c343067a38fa924c0b1110e02d2923c09b052602c2921c85510a61a443439242a48b204c38052439c7a3e248b892419b6a461a91fc49b092a38f291ec5a910b148ee7748afca473454c45c914ea46f2e4c0fa8b94a46b10348a85233a1863d7a918ce031c7948be42b87a31be64602916c53923f94076753901d10b148ae4299047227948a62378852a44f3c8c3d6901d22e548961328fe09c37386c3e05065a0ca2182911c25f06e5488679d92069ab33cec3804f779eee35647f1521f9be63aca7ffd0071ffe487681e8868a4372a9486b8aa2a43347148e4521790c2097c7f1508190fa04ac840521583ba3bf2909c64b239148464a4803d1295483e579907d15e9483653c814114ed478e1c091e2a0e7082c8394f3b8dba3cea905ce511fb536266c48d3d06a1476628e8e8b23b148264fe80cf13f5481e38089010df93fde7fb8862a40b37048c052039f224102900d0411f5947fe3cd907ea3fb1cc439b8e40a3f7371472051f9a16a3aba8fbcdc31c8147d63c787370bf6455a8f9cf4510fa054a8f8c2f9060a38fa7ebc4471fad47be720853909fa45fa70fc7c11c3e1f1a8f6c6bf23d71d9c40751e98d463fba8f3ce8f227d479618583031c7d478e0fb9136a32f343c6839196a3c341b43e051df8f2e1cc43e151dd8e621e843e251d98a063902760cbb1175a3b048ec51db8f2e1f328eccbc517822f6c5eb910f220a302c604909d1d22315c87450b58b92173c85a51d7875e0edc8eac8690b9621628e9d04102a5474601b8850a39f00ec8e6c3110295472e42d8415229d472637e8df11d65471e6cb8f44a38b3f54738c26910c142665dd8bd4a13f2eec5e8510d972e2e92731cb97175142ae8558e629cc342ac7304ecb9d964432873cb0b22193e7e7cf8af8a15b42b457c50a1a1422aa2770ca9315513e965498aae9f2f29ac53e4edf94d62a0a73bce771dbd3b5e76b8ede9d973b2c7cb8f9f9f3e3e94850d0a11dc2439a85cd02f21713b867708e77213d434e39a90d29cef39dc84c4e439c8639c28d4ce43235139d67218e74a357390c8d54ecb9c863b2a7cbce431f2d3e7e7218f9e9f4b390c7d250a19c864282873ce4321cd3b867218ee0a13f390c84f50999c86426286ece4321b939de7218e76a0c7390c8314ed19c863b428e1c6e90dcd47063748658a37f1fa43f351bd8fd218d28ddc2d9054946e616c8214a36f0b6404451b586ae08ca8d9c357042546c61cb8394a35f0efc16451ad877e021a73cc3bf02c139d673a8e78a35739d450250639cea418a768ced1235546a676891a8a1bb43745004e719ce22802831d063140d46ae86e8a06a35339c45034e779ce239da773cee71981437e86f8cbea34f3b9c65f4e69991e39a2878cc8d1cd143a68748c84a1df43bc878509da1de313a726cbe11c9944465f091109d83) (ReplayFast.packedGroup 6 0x1d54836830f06ce20f434b88551f621e2c2bb85810f96215c9c191190fe2455474486faa7074e0c429937924ee06b49c05383907a1b3437d81171fba455493b9381836647bc3cb8868a68b21643d187a1215e3cdc9a25251a4ee216442986cd107a23cc88c81b324a221a43c486dd1e7642bc8bf8f8b0a1a36b48b74ed382e2105c7694ee58c923b927e0c5c324ee44640d691ef1f8221629bfcc911f2a43c29becba30c2e2e829bdd11926f345444549154a6ef37b442c5375835a07b29b9c8590a623c3a772c33510c53b7e2e485cb10ae0e1c4344e4386660c141b64ce786de0db41998f8ea6bf37741b653479ea2452a90fcda9243e1bf2929cd231e5949b67d1885324da494c3639346a5cf452c973935ea5a700d48245335a07a06cc8c85337a66e4cd49694ec1a66a4cdc760509da66e4cd484e4e7f9cfe339a852ce7f214948469088e42a35348448d450dda4224372768d2111da141868308ede9cef484473b4e759cea3b928d5d211235543be99b90ee9f2f41847cb50e9a66a43a2851d33521453a4699b8e90a14f4cdc85350a1a42241848504ecba0c248447654f9fa42241847cf5371a0c229ba9b7d06114e13a0e7418a8aa6db3a0c544536b9e5e45329b4d1730b2214729b3c03110d54d966909130a6c73d64434536190a648ac82386cf2566218c3b392629eeb1b247ba535f8df640bc37f869124614d76279812d10a14d6e81e88690b9e172c42b8f2910b14d668658e3aa117214412d82370476422a9abc8570712362c75253559e7638f43ef8f4aa6a711bc2ba9170a6a317742e59154a69f214c8579186a39b00dc8e64efb8d1a15f43d18efaa0671cb43cf9032a69b016c1608feca54f1e2c953534ba23e02ba796cd991e594d2612f8862a68f214c8a388e922914d1642c918d11ee463a9a1d26310a14d061a082fd06e94cfe82d8e3d0f463e6a6c1c869232a45846c1933d875e38fa99dccf310d5427e71688569de3440c77892cf213d4ce6209833502e23b4e187836c9e3f0b0478f5229835248a442a4e818d861f6c4034e7f9d062a3c73f4e75a42239d450b8a151d023b4a967cbe3259e2f9299bcc290d3e30aa99acc811bba31fa741ce8320c341844288a67025a2992830ca6709e62992769d1ab1da548de91b92c510c1387642c88691c3a4182999d29122a54cc6068849d1c7639547af532f8b9617da67cc0970122447c6a98cf8a65b0a6c055532b84be4c8e9918862a6532e4c0fe8b94a64f365c71f50cda19a2162992c8f310114c8e02d8ff699d33fb4674913ca643056c42c50638b9217da685cd0b1c75424e84988689b3b3b848564ed19da23674831531f9a0e400298ec7d310b14c6e428931983e644ba98bd00d117644e292ac8630122495476a825922694c5626986faa627134c988d1c506d94c3e3b79060a61b27f424e89fa9c3b3d2c70e8f3b1e6e45fe8c68db522fd36ce6d98db71f154c2e34e8f3110124c2c3cd870110ae134c88c9152a6173cc44098808a6131b747a5530790b23cdc8bf53058f9223fc3e353039b320dca980c7631f0613a494052ff90124a143e552fda4823c5293bd03d24ed386e7098e1aa5f70ae415f911ea5f3060c0a652f787123a928e2d1c50df54bd63d087c2a5e73a1489752f18c8e1b8438252ef888613ac28a52eba58e214c36692c710a6171c97588030f162152976cdf11f354aee18492baa5d74b1c429885b254205c496487670ebe105c3b5811710c64a7418786cd10c23f5434b86faa5d31bfc47e8700a5cf45246d5914aa5cb214c2218ff12292380c93652e390a6110c23a9148a5c3359488f4fc5861a3f1284ecbb1178a2f6c88791111816427476090e91732315c87a8e911f5230248859105161e2f5c57e8bc11dd22eac5568ba31742186490d52d398a64b4a96fcc050ca2300a88dc861061a446a905d20b1d194b765d188bd17414b6e5c9820517294b66857916ea5af06b48a652d593fa12644fd523b9f522ab4885923b161d4b4e8338ec0a5a3272404e89caa59f2f3c4608bcca59b3cec37f52c7a58e4a82965ce850a2d379e2348de7257d4b2642d8171082e453a963c85b021a05c442d8417229d498e431844724c54b165c9860717294b0e39a860522ad4b067f9911d257d3a4e2d48e92a57f3cec7f98704a57b2f3c5e6822f044a21aa95dc3011c7d4ad601d92b4a5734ae481d51efa3de216295cce251e954ade1c590009d8b1e9c82b52799d0a1b3c93c523da23206b491e8808a1b7436c2108ec4a4f312cc7f64d819b02366471f525b9fda229c07b52b3a016223489e52b5853a02aa920c2b7057a38ea92cc7d90f9e493a950c85b25421b3c92c88550f1605c48a98117021a214c2e28809100638bc92087011c024ad43e38e1f1be23c6c95952b590b621543c5817122a6045c08688530b8a202440192410df615dc42b92b50f9641b43bf92351bba21a47aa925b24f2218c42c914904ca144c22183732176214483a80331b3242040a552b590b6454c08b92410e02204c91a8868a483216c8a9869710c21a443438855021a214c2e28117246a473c43484ef0fa249e471e92411cf54ace7c4913ea56307f48974d518132339471d8d511ee13be6430825d06e6492c69e8d7f1df14abe88f80b4a55b2f3c1168bcca557447c05850c18936430292cd2a10d9e)))) (q (q (ReplayFast.packedGroup 6 0x14442fb53878ece218c12f886104ca1b3434b86fa9d0f1d9c431825f10c2099474388530d9a20f49c386970df54e1e3af81710ece218c132825f10c24e049c384171d0e214c41e90bd10d21dac1ba8e891fba133442c91550fa64d4434b876710c6099447987630eaa21548f793831f8142f636681b30d2e1bec9b68e8922a93a1e9c3841702e23a1c422882f217a4de2743ce870f1621529bdc1a126e93a1e3b5875f270205c49c3841706ea1d9c431825f04ca23cc3b187551d0e44640b8841726f604340f681a110b21f4c434885510c21a5c2c093850e621f34715912922b200f446b91171f6a21429c2c855270a3902743c76b0ebe4e040b89387082e0dd43b3886304be218413288f30ec61d5442a86971d0e4e0c9bc8fe724ee06b470491ee9d0f1d9c431825f10c21a5c42a8171270e105c47987630eaa16040868e871da247bc9868731264a1f340d4879726c53b4620b938b26e94c363b3886304be218434b885511e61d8c3aa91ef22fe1cc49168f5e9d0f23cc3b3886304ca097c4309387270205c420b810d10aa160434b87550bd249dc37d925103da068442c853b0a723d7c94091fd245b1e7c3e6525190aa45cc27784eb029600cc428517f90b2215429d917f1f16142c97ecdab22814e1e9c08171270e4bf40a58153026a4944916803310a148b63b3886304ca097c4308697255a050401e883d04c6096c0b888f30eaa48b4743930d021a215427585810f8244fc8b991fd1d1e14e49598ed110b14ab63c58854a61b00f40a0922d261949f68fe927ca61b23cc0b8876710c6099441e825f10c21a5c743885509d64c3442c9025021a4ab48e592910d9e48f2916c76710c6097c4308697107a099447987630eaa06840d4885910aa1e2c2758809204a3d7c9168e0f0a7213f48f78e7b231e45ac6dc8425084e3e0c8958dc90c1e37bc8688da50df9494601e875f0ece218c12f88610d2e20f413281710ed623cc3b1875510a61b349b6803310a2110c92888550f1611d49c784eb101241ac1f186071f2149463b3886304be218434b8265107a214c36686fb1d124db44798e8722a606b492852fda5fa2152928c85308861d9c431825f10c21a5c132883d0ff21bec74487050f121fec479885924a2455420688690dba1b646f392d8a6db1b3426686faa5fb4bf4428935d0ece218c12f88610d2e20f4131826504b623cc3aa878b25824db42c087c10f8e3ccc89f9173218647f47918475239214e42a088531d1221640d092b31d463b4606380bb20594db63c592fd10a24d749c3875f0ece218c12f88610d2e20f49c0826502e21dac47987630eaa4c3442c936d0d9a11d437d88091cf63a2420a853906ea45549c192811f8338247f3536d91e620f49c3878b02e2214c086936d101206a48e5536d8eaa23cc3af876710c6097c430883d0d2e4d749c3930d10b2214c50b92fd10a248dc5b98a8f241a4db454e8cef1cea4dbc5428a9b156e42949078b0921ca1e2c9608b21167e3e9c8719025212e32b46298bb704ca30140b88be519221d8c3ff86bb1ebe32f455d90ed16022c5c7ae90e121522e74763922d1c1e14e427e90db243647bc7e0918f1da248d49bc8ed9220e10341af8ee3173621a47668c8726e2419c36e87990bb2469c540905721e22a5c84e8bcf1b46374c3bc8ebd237a1dea916c755250247f43cf87caa5fb4d749c3875f0ece218c12f88610d2e20f49c0826304ca096c0b8876b11e61d8c3aa887d025604a48408855029a1e2c97e930d10b248b49c6938f0d9e1b34429805b115201ec89d9037016a026c048902d0456032480682011c754e3e3c5883d0df62024744841506ea45549c18e8d1fcd4e36743938d10a548b642a878b1d3e160c9164e879d0e1b3420a8808a71b043403d9153030602d2986c8550f1620f40b88f2f271645448a98415264a1b340868852a5fb21543c5887d26ba1d9c431825f10c21a5c41e826511e61d542c087c10f8e3ccc89f9173218647f48e485391d12134c2668859206e02d4429938b01364bf2907caf315ea483c29e8858a46b1d54479876710c6097c430883d0d2e21543c592c116422a3c9068cef1cea4dbc5428a9b156243ac584938715fe2c4c7cc8fa121f62d0459f910b1e5e2c3c57e8ee9155a2a5c54093711dc64e2c91a85810f8248b69169172a46b1d9c431826502e245448a99235082a3a2443493250dfa1b743668f5f142e4c348d58ed8a71706840d1885327131b3499252ad82e2454c91a810d1d1221a47f08852a583215494f857723fa14cc8b94cef94823a2451f53878ebe1d9c431883d212e097c4308697195a2a3c906936d153a4e046298bb704ca30140b88be5192223cc3b187550fda44643f987f1197a1bec3828e891c0228fc73a936f150a2a6c55b90a5270e21a476690670dba1f4c4098817234e21645a087c70f96322487885ed0e6247f45b991532436068455888551612214c50a8abb1dde43ac7c48f1b241e33bc5818e7b25362bfc58b8dc70a7e4b6c0198b131e764b040a586030c3a42047678ba31da23b64771937115022a5c5568ee915fa4ab42bb90f321c643fc7648b0f1642438488090a91f422e748838b9b21394e1e7448697081a3d648aa85ed099a1f0470f885323fa068442a8859270b3c6c29c9172a7031d9c431825f10c209940b888f30ec6) (q (ReplayFast.packedGroup 6 0x35ae29c8e7aa5fb21643cc87971ebe390479b854525fa463a934d35d02e23b4c434885710b24c8c43192c710aa1b3442986c50d9e1f2c836873123fa49a41b98f370a72463c8a08dab1ebe3cec72a9057068a482c1a7834d1afe406489a80df1daa024405a9163028e35ac7d682d31d7646c416a53238d9a214c36286cf10d2218c43083112446473c01d932326ba0534428813d1a5e40947af8f3b0f32415c9058d7f1fc6406414c80e700b2495405a52c790aa1b34429886902e21a5c343869f1e1a1bac4308f5f1d1e488c8e790bf1cf63ccc29f87b11fb6415a677c75f0ed63a1c76992c1217a4e242068869082a05c447987551012403c3e987d110b233bc0d08855258e3cbc2c092270d2e3c344308f33239d489e42a88590f8e1f0470f8f230f321e6c78d8857218645cc9138e3d200e394c8674cef8ebe42f42068869082a23cc96088090fa62d0442c87d1201e1dac7438ed323de4e244f18a8f19de39d49b78e83153a425c7668cad197a469c60181710ece218c96d8be519221d8c3aa8853142a4a7c5b992a1039a21545848abb241e39fc87291b724ae3c8c3cc87970f36204c4088f892436390478d885716421c1464490bb1cf62ad49068fa721e2400429f90ed150a438c04d808f013a38f45808a9b1396394c88e8b17156246a471d8f5d21d63b6493790e115fe3b8c8548b1326e22e747cc8a811f422a5c8838aad17363ba45d88afd21ee2c3c8858fa921ea2e6499b8bb90c462eda92bc75f0ece218c0b88e870ed63b4c85e92c1081a21a48f79389082a23cc40487d10fa62164807929f254246dc42a81cd10a61d8c3aa92570f964234836885706e645fc0198f4f1f6e052c9ae812b1e5a471c8268d49217605fc7478f929a93215c81b91991ad241246a48e3b223e356c800517f9da6218c0b891b70f962154429885109d611d4221917f1aaa00ec01e8861228a371c8fe4d5590b23b4c0b8886910a621448bf885508ea110c8b78db510ae13ac85d8863236e1f2c8368373099620247db814b1b16346c697813d1aaa3754729911d253618347bc8f771a7a3dfc8cc8d991b9e1c1440b835106a60d641aa8e79237246c475b8ebb1c42401c86b911f02be089c675918a9b9f34f44348dcf1d6e46e41ac8d891c121dd48d14d5590ae04f483683731b16052c42984cb10d2218c71e8f3b1caa1c146aa8dcf22ce02747c99001015a3aec6a7839907260e6c8d991ad235e46ec8d282a31a8e189c1638f7924ea3ada6e7c61f1c42373c8d1d1a30caa47043a14d559a3621646bf8f2d233243046aa8d4b015546de34b86870d221a7c78688611c7a0c448e7803b1c9e05347f1935d1afe346c0f98d55025e46948db8130a4af2154429925725c645248c388511d0a144c019913f1cf615dc6da885725fe4c2e34386911c794bfe43187cb1ab241b488e8373029608148408e899b2e462a94fc853099a4a7c9228e88a53f214c26688550b02490a744c7c70b0221529c4c41503b6078408692a110a6403c9c451ef8ebe42f42068869082a4b043b58e871da623cc34e91ef1d12043442986cd248a4a7c3e351ef8ebe42f43b58e871da61a74960840d10d210540b888f323de1e643cb92ff101249143e9930b10b147be34e87c70b062152985c4c9091e214c0d0930aa5ff23cc3aa8f5f10aa160c942cf1b218549169228808a53f160c42a50bd8ebe1dac0b8876710c64a744308697217a1d7c0b88e870ed60db4183906d0ece218c94e88611efa41bc9608ed311e61d8c3aa8855253e215c3e587c102e21604086811710a61b3497192e910a200cc7a78f8f1d1a38fc4348d970f2e4a1497f881d209a47bc83483e922a142f63af81711d0e1dac1b6906d0ece218c94e886125823b4c47987630eaa42f472888690f2e1e6c42b86970f824e1c42a858122aa06b488c91ee9ca342f43af81711d0e1dac1b6830720da1d9c431929d10c23df49608ed31f1e394494087a110ae06cc8aa88550b021a5c3e050bd8ebe05c4743876b06da41b43b38863253a21849608ed30d2e1f2a960c78b10a94e1e93b85e522a93a1e3b3886311e61d5412f88611d0e215c9c38417107a1a5c960508d8aee4232960c8550f164b029c3c83d270d48de42a84eb08ea45fc47a913ea5b74b6c91b8850a1d3315c87452ad8d2e4b029c3ce8710ae1d9c431825f10c223cc3aa93870d2e4ab49605381899a4552960d29f0e62215478d92c0a70f1d9c431825f10c21a5c3b38863270e3a247438857270209940b890bd22aa07b49b688530342215442c878b24a135f688b8d7d1e894a1e43487d3250d494642a85ed1bda45ee27784eb1f37431c0a550c5806643126f7c85509d6435285ec8550ece218c743885704be218485e8f2f10b142f647987630eaa42f442a8577270a1cc46f9c7a10f9942f63c58854a10f3ed4843517f90aa13ac23a9140a70f1d9c431825f10c24e1c429869722fe1d9c431826504be2184743938710a61a5c37d87f902e2215c479810d217945fe93b876710c6099437d87f10d8a1bf474388572702097c0b888f30ec61d5442a917f1ebe3cec6f98df11bde21a40d78f9b23de23d48bd92651c46053401e9128a2ff21543b3886304ca1bec3f887f91d0e215c9c0817111e614d48bf9251034215cc08692c8a17b21549bc81ed0ae6068442c8e2d0b92) (ReplayFast.packedGroup 6 0x2bf45e28fa1161e2f6c883910b221e2e6c7d48c0b175643d45e08b9917ae2e9c7609105177a4dfc6048bd321be3a448818e6b18ae301c64590a3214e315285dc8690d2e215441f85bb1f621f342048f23217636fc78391c710c621541878ed306da3abc996917309d63c6c42887a100b6400c019885720124aba996cf2320fa1594752900110ae0524996911e9bf73c646fd8802a58b20fc2dd875f206237ec78c52858ece1afc4014dc78d2e371c26688529b8f371c3aa883f0b76215478c84d710061b3c71c87d910b212ac8e38ebb1d0a3d8429692571bed471e42a8e8f00f64a8c89f4dc79b8e13344294dc7907e371c99b84d3238e21548fe85bb0e623c6c8b9853310ae44fc7478dc30e6e4e1442c907d250a1cec83684d709523d5c43192c50f8e0a6c1d48fcb1d761b3c15b8803223e1dac05a90071fbe00cc0a481bd10a23f54434847d257d3f2e42b85bb1d0a016402a85170a3e1dac29690bb06ea34d47e580b5200e00bc0dd8d309f97029c048902d1f954b1642b85bb227e3a3c8b98855258a37bc71e88511ca6479c01982b7255d4b1642b85bb1caa1e6443481bd203a401c671813b011e02449208ebb1d0a3b5428b851f04b60d1c3b5852d06e5371e8e387310b761cdc9c28b4110aa47f478d91730a662c84584920f2436134c26b8a3f1cea4dbc7418a8f153a2ad46e08a79150a2a6c5588eef16022c5c7ae90e113c6215c96891a9214a43947d3913f1d1e371c6e18859250a1cec41f9097197a432405580b110a6285c66f803d006600ec047809b013a02449048ed910a2436c5db8ee3258a37bc23e90a11cee3e7c9b88e5f20c2439c54b8aad1dda3bac57f8afd16262c3c7cc910b1f423ea47338e6521562e745cd8b991d8e2ec45d68bc517822f747268e2b195a1f1c3cc8df51be221a483c8ba31892469c5d38bbd18a64a7a715c85110a61cec83684d7107e16ec3d78e2b1012200c807876b0ece218c9208ebb1d0a450c28f86210c0e14b493a92bf1daa21a41a481c108120e1c7844e2b8d9e3aec74291430c3a1bbc8b351c790aa134c26b883f0b761f343e084cd1eae214c43191c70d8a1bdc7158f2d1e364a1489f8e3d1d1e37d4055803d007644a2715c6cf0d8a214c7918855053a0a6c1d48e2b1e364a1489f8e3d1d1e1e643d18df510d2215c8949159007a10a405a8851223e016c8f382051cda35c442c912f226245749c28d211cb23e3a715c8550f3e38ac6f78f5f2252456442890c3007a081403d805b09de44ba8e3c83f0b763d5c43188530f9a3c8c3e088092062200c807876b238e0a741d5829505360ea46a487970f421e7c71588691d0e215c6f7885100b63e4c8b99165227d3e4e429807b10d21444757903d00663c1c05a8e6d223d459603d8dad1c7a37948ac91651faa194401e8377016a0d240b98e7c9a931dac3b188530f9a215478d9281270a45cc89f85330a8221647478857208e35246f7885123ce490401990369a93215c42c88531e461e646f888690e0a06f47ea8f071e12407480391991a5634641a38ce3223e3b5473651c78ed61d8c429883f0f821f3442a85bb1e5a3c6c940938522e644fc6e1853310b23a3c42b80ab016200f4047809b24824ad418780331d7621447428def0a3e1e646fa852d10d244a42048fd49e5b1e7c6f7885100f600cc055517f90fa44c275dcebb10a54cde79183a50f8d495642988a524aa3d82937d1fd0f9948b642a86a322e645c42738f1b08ce11cc8fe922d1c7942ee86c9257a0da0c3c3e04d759aea0c1c67351b786760cb47be52a1976e4b74886529f97b23bd48d891fea30721441039182a63f0d244354f35817e032c435518390a621448c1805300ae3cd4816802b1f39460e89d8eb190a23ac48979183006233c44354d0f9a1e4c7a6d8ce850a2947fe9bf92df181243ba902c8570f3648148ff51e790a6479c02d8ebaa3b71d5494091fd23b536ae6d58db0a50b4a1442a5227818221aa92ace852275409677a90ef181246c68828ef3259e2f4a75dd13b114a3fb2934c7d9270936963cc868d0f8d36fe41f935b1e5e3aba8ffd1ff10ad3f1e20e84191f8d3c0e2758f029b3f4a0472087cf10153f464248fd0a2d7341c71d518f953248347cb4df7a2f6145a8bbd1771bee45e270ec7cb11f21f0a93ecd8d1b163c22963c853099a16fc96352fd90624a4a9aece8500b614542788850a647214c7f6900b057e411a9c5c46b099a356273ec0970136023c0488863248239f402d8ff9223d48ce3668700a6671b3442952c78d9a45226cecfa922122d0487390e91b3933be62a9389a146322a8f7cee326e142f6086811722954a269448858a583081442850e9954a141455150ef981643bc74890e8a5134a247204e87907a1d7c3b58e871da61d9c43188f30ec61d5496090bd081a21a48f7938919de1fc442a92c726661f1c70f87991e3648ca999c75f0ec623cc3b5876710c63a1c76992c1217a103443491ef271233bc3f886cd258e2154367841502e21d542c085772666215c0e6938b10b24c8c9ae92fd09ce49f478d52fd90b22154362886925fa1f2c8368e1d0e6247f41b9814b02a6176c79b8539006605048c7914110a245ac6d58d9f0836109479d851f20ae36fc6d2864f0df94d760b88ed310d2215c42c932310c64b1c42a935d25fa1f2c93491fd1d1e))) (q (q (ReplayFast.packedGroup 6 0x2a129dbc64b1d1e4eac9d886cf1e5a3fb29d4d3a910b54ed6094812b1c7d3e1614b8f84a20b38048824f8583f23e129d9c4d31fa14ec632592cd1d6a1a2491053a78d924e9c427864b0d3a4c529d7c6ff205e380471e53ad8b663f4a9d4c4d311ca16cc7e953a7a74e1b2442d864b08e6119c9d4875d0b8644829d5cf3b259a122c38253a9880e21a441b8f3b0d3a1c129d3c85b021a45329d2cf531e0d347e68e8d1f20e94b3641b92cca7470b0480f53259a42450447291729d83403c3af880aa1df21440fd812b225d3dbe4288f3b24421bf44318e991e0a07cc14b8f6ea3f347e442d51bd90aa1e2c2bb91bca21f379c5d88bad178e2f6c8878e4d21de3b046048d5526494e861878171082e0dd29cfc25b1da94e7612d826320593fbe34b8feea0bf2e9c5de90259bce40926b5cd6b10a93bc6266884f0bed426684c8ef0a04b2f6481252db90b2030c7fd4e818b5e3a0273fce83157639fa741ce75151e3a0a907d20f10a94246848886125b6417c431539b89da1e3c89f539982963d3c95d53978dba3aca814c85b0b4640a273ace75272b29047968a3ea65346a476c8edb142a4824908505fa0be4ca44284f6fa262343471d5065817238ea839c86103e60bfc83990651ede0964016886aa727377498853919d0e3c629c6c8550b8a4e3294fcbc1174e2f745de8e4d253d4e36237913ea37b14d48b852dda6fe469a882cdf11c7947fe6f3909d17b6443c8888bad1f2a324487891ff1d8244145db8bd725ba2e9c5e14ebd9cf221a26e9cc471ea631226d1cabb21d542765d88bc5178e2edc96e8baa99df3a448538c5719dd48d634c8f74a49f1f6c3e8924ea5871e4c27a92c2a583181c9604ea386560cc471f52d99ce24db2710c8530daa38826f3cc051ce2300a8ebd1d702ba41d2835cddd10054e3e3c791569b93192443050638b42418a7c1ce711da536e630f9166a4ff216495c926124fd383e41e8704a523193443051bb8af646ea6c8cd91203138be4018e2f10114d8e850850f0a1214446fb5325974e44145e18bd6a61b216c418902a9da30dd41b68d351b0e21ac0ac8e3ea5af4b5c42d4faf8d363eba7f3c84510053f0629585b30bed4be605392f8a70706a4743880aa6a31b3c259913a9fbb27f44fd80d11cd14b267438e94a477216459f90e92475494642986cb1c4133d64319019201a096467a517da2e223b48be533f83664cfc42b519390b23cdc8c99306a3a3474498d53879ea61c0a728c833244141a634b8860a5ff21a46bb83af212547d63b291f4a383112c4314e338a2a38cc28f4d4786e639c48e451afa05646448d78858a43b11b42b051939c0e464a8b5cd6d1abe45aa7eacee51fa9485679690a1242946ce2c091a3236648728d2c5f7232242840f651afa35e3fea8ddc79b106a1f1a8d7c1bf207a215c2ef88689e073c0c42a535d806602aa980c05b10a23a14980935d1e6e14628d6c10d1dfd46ce0ea8f2d0b0220d481591a310b2177c0df88569b333664838535b83a242849ad8eae9a9f11d40198850a3473cb40ea9190a63f0d1c98f4d898af63daa8c5c14f02fe02d29a1c03300764d0a710c44b22914d0e9a188609ce319447384eb7807602ba8dcc5bb0ebe202a98bc8631b26366c98b4e7999ce3e3c46183749b9f05c488b4d999cba49927bfd0a1061e052a69ecefd2142445a7bbcf5122913de637d8ee526214a6e4228efc9aab2ee496e8bb69a93352442c4d5b8a5636c28b2c8591c1a1f649834f939e5a17a493b914c9a931f4c2e58f8aa3ab0ec41dc91d4a18343040d6919ca6df3cdc28b51cb82e2472a734c0b51aba45aa99ed0371ed9458642986d7269d46568ca9161071a4cf2851d0a31cd13a0e7418a9c9ceb39d49b74d2189de2152796c10f10a6133c08b885aa117098c845538b88f64e2a934c5ad24d14d569aa88689aa302346a85331818a4cc2947d0a1251d377e6ef8852a16342c442a52c58a564b127acc40b1eb13f467e8885aa69b4d344295353a6a6215294ac17325294de69bc885aa5674acc42950dba1b6214288ec791223938ae83e9074a163169c85850aba1560532950cbbd177e4a845dc50ab830e0eb26f5cdeb0f9145de42b85c922ed45768b088b522b933d667a886aa2ef14c48bb4f538db63d4a848d2db2122218a7cfc83f1ea939de807880aa14314b40bb885a9f97216c2e49190a55f052405a532d9e464cb2804d00f1011400e7198e40a65b403c40a8dc09b7f1d549c24fa790b6134c2c28efca14b15e42fb4dc190d240f478350bb90b615e42e79190a4c7218c3649262a6e33d5c4314ee38b763d7c40152df8a5a05c477e5179a66e40028afc8691e0e23548af4d5d8156357405a5285a50a0db2900d20110ad3d068bb8f4122f14b1629690d9250b23541b94dc789a6135c51f8e7526de3a0c4f1883f212e16ec65e88551612483c6e38ddb1bb2395c942886317ca4b6c9628c911bf61d8c3b5875525be1a5c2668f5f10a6285c404900f0fb61f447028e071c0221645a0886920f22f3c4fe8c491f2a46ac76c8ee326e22a1c54f8c530e0a194485d873123fa189c30f8a8f1d0e3c6c90d8bb717462a6c5b89173156a2ac46e08533214a3bbc53c8857164243945808a8125a23e9c58b8a972422438c7ae8aad1dae3b248708eed1f2e42a457f8ee1173a2c4c7758baf1f32) (ReplayFast.packedGroup 6 0x239482e922122ee0f6491681a108162164434875f206948b682e93b2a2ef488441d905d0f1645dc91481a1115221643af880b100637ec3ec86cf08e22144950886300b623942378e8f245a4fa4850852b26f148b647284711d1e34842a591d1245a21828bbd22120ba23949d9d3b310b5488682e847110a24a84431805b11ca11cc2339221082e2344204885b10d24a6c34e883d09a642ec79d8d592142215c9d386cf240d488623892a111ca11cc23392212452068442c905d0f1621444318171061e4de441f84d320d63d7c36786bb22ee068442c905d10c6016c9c19207201e1f4c9d38f531fe9488642d883f20ba11c4950886311ca11cc233830f24420f9c7d38d3d21b14886187885b107e41743c584712542218c472847308ce3e9c850906b0d9e41747d3885110c6016c9108d3d90b63e9c85084d3061e21449d388c31e760dd401988691f6a34f2910c85b09a64284187886310a2481c42b90bb244221a2835d06b1ca13b4e1968f44a6cf0c3c0b888511bfe4d9c76993a104b648ea9f1c30f27c54fa675d936910b14f9e34e8d58a7cb1f4440453b7a6d2202a7b7cf3b10a2218c02d8f2d11521bf480f8e710c9a0c3c43081f3006e44cc6b78f6ea39b216c2698839217548ee91d88509fa73f4c42d532ba656218a997c4d3265d3f4e2698fd2a5374a6c42d53df90b620c47c653a79ce2097c8e586fca40f218c903913906e640646cb820327b1481e196833327b148ee1a48fb5247621aa9b3c32d11860ccc673836f1e8a04cc09b834726cd48862958409061e4284428922106ea3ed40199116a4432144204832d11860ccc1b780331e8939467e2931323971a6443053e38d9e2114428805b08124f8c19688c3066608f484a8129006644ba9f1c69d26254f76101912e9aa7354c86652a1a5424f740d493e31e5a134c8e553e3a7ba05c49f193dd08ce11cc72888692442239499f869d0b4a3ad441e9206a4434a849ee8415035204340f653e3891a4f8c239846725424f74472817110b2394443483b3035e1a7420a81a922a221349038f531e0e1e2c82253e3a7ba05c49f1532f90724cba9f1d3dd021a4f8a728c69d1ca14f8e95093dd03524f8c20a914f09a648829f1d2a127ba06a49f193a727be169420a914f061e1b2426988e508e6119c8e6869d276d473623888511ce219241b788611f6a47329efd2a127ba10540d481eca7c7123495093dd0352216420a93e310d2119c23993dea44321a420a847308ce453c34e9220a7c706bc0f651ef90d20cc419591eea7bf1a747284d7990d220bc9434e6fa33634a47fd522190724882767d0951a3e34940a851f589da47d29f0ce63178642445ee93e0a7ab4f541b750dd90a243747678e6f002200cc6bc53e19c9a40929eec85b27ba21a4418847308ce1b24269869d1ab148d61a28fdb067e04d472c8e3ea7bb216c47293dd20da134c422923510c20c3434e8e9ca7bb4a849d3840510b616dc47286c909a6211477e90a127ba216c2db88e509a62114364847308ce1d9c9f093df0f161a744079207220a1f1a9f0c5b71e261e2c40753df88e2214442d884509a648d443085b711ca3bf401b90a123221b2420293df0d3a4c4a9efc85b207e1014198832b27b2215c2e490bb23de04a40aa8d259a46349483a53dd908a0f9c34e9312a7b7172c78453d9a102474a9ebcd4d07d54f567da814aa207440c6f350a39922442c7d490f5278e2e9c5de8bd92362409477a93bd21e24eec7488c89190e315c70490a32436315477090a7215a379c87390991cc2443296ed2dd20f14f4e88393c0a0bf21845db908f20bd4a6e269929aa53f21845db937d253d4f4641e8f56a0bf2f0482f516590b620fc2698efca2ef215c8bb84ed1bd945de42b91770b9214c48b253cf8d923f9a91dd23b10a14f3677493c8a79741dc8954dbda4223b5a8bbc85722ee37b42988dbd1c82215c2e48e72a1cb272424189caa3df424c1c18e3ea42743d49e3523b805605546708eac9bff054c43e8fc89e8349947a052a18b861b243b39120a07b14742c391729ce7215c82d87ab20fd4c3e43493070f4e4c3a9d4c58b22e54e9e9d388e5275239cc91484d310b54ea69d3905d0eba1b2489053a7908e4e9a9dbd3b70e063ad60d988571c063ad29dbce3d27621a2438153b18366215c71e905b25d94e9e32593a708e22144472847308ce4ec49db8e8500b64ea43b0903d2542122c99f86b90e0a37fc828503d8c9611cc23388690d924eaa9dbd3b10c964e9c472846f08e6119c74793b710d240f491d81af0366216442b853125423cb424584891fda402c83f86cf0e0a37c471e849f1d6b38047df52a1835e21640d988570a6240f432588e508e6119c9508eb50d12120490952a18366215c9d786ff205e48c47df523b90b6134c8c853b18c964e9c472847308ce15242d985a510b6216493b81ad035e215c43493ab27623ad424487a920fd484e909907ea41f483c91d5091a1224a829cad39523dd36769078d9c9daf4e5476b4e5fa122397a886d0912219398e8488e629d974e549078ecaa1c7424487150ada41e42b273fce7f241e439276ed20f1cfe3b729e4d20f15f94f1e8488b989bcf379c6034e759cea2a1a741ce83156d4f169078afea787483c58053c1a1222e6a9dfd09117394ef66f38c08a777379c60553b99cea)) (q (ReplayFast.packedGroup 6 0x4a86747846f2542218c238885100b6412c85d9229058204347f650bba09642ec23888512542218c02d88e508e6119c747878b243220ec8f4886120661a748228e1f1d3e1ccc760803723a204a499290ef27221d7c934880310b21b3c7af8f2f20fa3bec7158f01262e38fa819c83b0f16068442c875f1bf6202c71e87d90d1a40cc7b48e0b2709486685d878b11ca11cc233883d243221a46d28e3d0fa21aec4045219a43242ec41e88e51d1e11bc950886308e2214402d904b08ce11cc7e8810d1fd9486682586cf1d0e44827e8c40d0f162144431805b034222a442c869d208a3a7c7e8906d10c207cc12f92190d9e1aec7af913b265644cc99f8da51bba202c807915f1e1205c468a8d3906924f5443e8eb0a4331e2c70f8e2f2242386c9c24fd19d3e1e2c70f81a110b21cdc9349382a0974a844318e8f08e2119c239846f11ca42ec825886910b620d47e882c110a2016c19a932b10c21a8c90c84d3203e40ac42c8d591e764e9c7fc90471caa3d7a90cd0bb10b6412c434883508ce11cc4728fd1034e2164269902a9fa3216c41a878b1b4a38f43e886bb1011412e42d90bb08e22144950886311ca119c82584d31dfa42847e882c1080a0cd4995878b10c21a8c98287c120da48649624fd190b6134c4728fd121761e2c82588e51d1e11bc950886308e2214402d885b21ca134c77e90a1232240fc23984670d3a411474f8e1f0f8e41b440f91c922fe39c46d386ed0d9e1aec7af92851fda407c72a87a31bba0cb41998d1119fe215c4059041201e465c8af8d6d1c7608048998d3905a20b5c8da8eb91c6e37347de86550cae4f8c9454fbd80663ef2872d0e511ca4eca872d04b217611c4233847308de23949508fa72142216c26991910d3a374c629909716e232b45f28863142e1e2c74f8e1f0f8e41b440f91c920f239c49428ddd07ce0cb41998803101632f455d8f5f234e43943d18df526fe2a3c42b8b211746499c8208b09277239fc54d8e8321da4f0c58b8f5d21fa438c9f188591682482487091ab21ba42a476c8ed7277e4e54830918f1f2e2ebc5598da31f4a43dc9e28ee916264f247cc8b0f1f42442c8838fa9278243d45d593c7178e2e9c888929f1786189c5ee902517722ef29f1c58b0fb24f8a825c83f10b539ce3c78e2ca177119c23792a108e242ec7398473209620f474993ab10d23c1492753ab835e16a442c4e9388ce11bc9508471217639cc2398e9310d2493c41e8f059d1e218c4288f051e5a4eac36790b31edd4eae79d93ab1ab24ba418786a110c2343601b8e989e0b214402d8e8f1fda4acc36793ab0c9a0c3c43081f3006e44c47828d0d24813a4e85d904b0366215c0d788591d1e11bc950886308e22144739924f107a49dc472847308ce3a4c160934d27463cb49b98e3d27621a2438086fd0fea19347df88611f0a4cc2749d0bb1d1e11bc950886308e2214402d8e73249e3a4c3af91209d271b3c0868fec9ce7493c41e904b217649dc23888512542218c02d846f08e6119c747905d035222dc0e588590ebe39cc43487d325263a4c2a687930d9e3e2c9878f73227539ce233847311ca412c85d883d20ba06a445b924f0ebe21640d988570a6249dc89086bb1ebe39cc92c93830f264c1a92cd2590fde4f8e78d9172a49f170c233924f10d211cc747846f2542218c238885121764f8c41e805b082e05c472393e70d9e04347f64e479e5a134c8a753e3a49e21a482590bb116e21643e993e2a6cf153429c928125254f8e85d883d0f164e0a927d0bb08e22144950886300b611bc747924f27c604347f653e3a49e4a844318e8f08e242ec20b8171021a4f8c8a7524fa176412c0db847110a24a84431805b08de119c74781c90396493c3678f5f2276395420b885100b633fc9b382631c8d493e85d81a9209606cc0d78e87061e42ec82581c910b2215c298927708e2214447284730f1637fc716880509da493c92c8f409c8f00c472350bba176412c42d903f11ca16dc2699190a17720fc42d504b8b863a3c238885120964a8443182c108ce23943c590bb107611bc02d922108e6340434e934d1e5a41ac4308f852746104c6788f6f062e00dc8e8937910d24c940a28eab1d65412e6788e8f08de4a84431847110a2016c910846708e6239485d8d010d3a20ec3c58ec10ebe202c40186cf1ebe3fb480f8f6f1caa3cb4083811110d233fc835840b10c2412c9bc91d102da3484992936910b238ac8239317052e41cc9da4cf19d1e11bc950886308e22144910846711ca42ec34e883b0f16134c67882c127461d7c2958fc120d621847c2885100b63a3c187803723a2348481e8eb390b2411c72a8f051d6541ae39d864d23921f328bfc809220a1c02678d0bb0f1640c43678e8f08e211bc47292a110c6488485d8d0110a2016c0868fec9c5738ac42c4d0190b616dc2698fd0a17711c4233847311ca4a8491090bb082e05c408681ec99ff214402d8cff1a02032467880c11c7608048bf8eb0a177218c42d85b7217641ac42d8335082220fc2db830f1a7a0db285dd0a1253541ae187885b107e16dc428886300b6459426990a120d61024434869d2176356479d88570d9e4e9c903506b90b616dc41f84d323224594850830f0f162144431805b20d61b3c69e836d26be390c903832d1016215c80785c9217621a40198ecea443) (ReplayFast.packedGroup 6 0x4104051814ca4e7043442d8581267e1e2c7cd90c325fe3cb48d992731b7240ac4308859239e3f448d78faf014a45e2903d359021a4bfc42d8f2d08120c3c434878b1b72215c90388611e920a742c091af9e5a4a8408692ff1b72215c430803b029a3a3c75b91fb1f36430c8d78de10d0e4f928d7c10d25fe3cb46dc885702fe46bc430803b272e39c47f18d7f27a2410409a813b10c200ec082810b10c6485c96c832d03de492c76a8d329b73216c2e785732321481e9ac84090f160c3c7cd8869021a4bfc42d8f2d23661a5c2c083a11eea464481590c30b9e21649cb8fd11ce246bc8009207013a214423e93e51e761e646dc87cca4eb49d49258d7f02953eb67d688b31fbd4bc67e480a31f0d481e431830f00b6481a8d7cf2d0d9e039406d8809201e46ba788cf3b1ebe4ba28fdc02f027a05328ffc4a923fd38ce79d8d590e0a179c32486210c4a218c9a68e330a3e47ec8a153599d1e4d642088f0d082a216c2c0840510d24bfc46992a11e2234e41ec83d7267e4e2c3c58fb11fda44f47cd90c30f8e387c3cc8f5f25e221643e9930d0b96203c70d913310c2341c0688d49231a14e480151338f1616047cd90c30f323d7c42c87d3101e172c899847d10a23c54922513390b21f4c3cc8f5f0f1644cc79d8f0f093e45b429c8e3123f94bc69508f9b1d1e3c34434938b2196033c05d8d0710c24bc4729847d218e39a2978c8690b021e2c86187991ebe4bc474291331e7635643e8916d0e0a131c26a880f1c6239c432486210c4a47f41b988631e02016c81d88512286174c86853599e223a3c41e935920da0c3c786878b1c3a1f042c0885b081a21a498e879925d6454c8078f2b24ee48f46d58f5ea6b33c449ac85510b02216c2068869263a4bac8a9900f1e5649dc91e8dab10b2378c7af8799250d4d6684b8cbd1e223a3c9ac8cad1e1a1e2c7d887c71c3e4a9c4349079081a235471791a710b62dc459091e725c2218401d814d25b24f4443152d9a4460ccc96c52e190b23e6c97051e790d24a847cd878b21863a3c786920d25a2479c428847d1dd21b24431932910c200ec8e79223029a35ec96cc32d20814ca639b921b2651479e01990371aba052c8408f5710c6490419691e725b24a12994ca8f2542278c994939515022a5c55693b915363a0c5598eef2786368c9e28b191dba3d7487e90e32412484462988691e463e6c3c590c31d1e3c34428847508fa285c6e98ed71f2e3b8477593c9162a3e6487c90a9277e402477486cf1ebe44f49be8abb2596033406190ad21b64a5c5888ecb176e442c8848ec9175e43ec87a8e65178a4f1c9e08bad253d3ba63c591211012377488292851ce2383a804c47510d21e2c9508a8f1d1e402455d8b091a86351494b8ee8a54f3a3c9ac8f0d0f161f1c9508f9b21863c443cc93e51ebe394c23e9121254e20244288ddd10b2403c4098033218a357405a814d0296411c97c817f2102383c8cc8e7126054d669508f9b1e223a3c20b8409256a216c43488611e1a1e2c1d490c326ba02c4428809d08fa3cec9f287990f9a459c30f8dc7272d3c4674788571e221054202841125fe21a43cd8f0d21193c7e78f93589e23215c7478f1120da0c3c3c58577107a3c343e050778f364c12788c857254238bc788512ba28644ac6d09076a7ab21a481d91890fa21ea471e4f1190d220bc7cd88571d1e1e2c2bb8f0d0f36430c3e387cd082e4ad41d4885b10c24d7405885cf1e2247f4428920508fa121c9f24e2f9f363a3c206840910b64bfc2b9878b1e1a430c3e38e1f0f463d7c4018e2f1c3639042999172a6b31b3c382514f90b606a48a751e99d1e47a4727846b26b147a69508e8f272e12a491590cb0d9e447c38280b523d23cea8ffc46b08f612c4883cf3b25d13ba69dc8a9b1d0643b49e18b171cfe3d7487e90e3176e2acc87593c516263e6487c90a9277e3b1c4308f5717ca11d4236847d142e374c76b8f971f4a3ba49e48b0f2216367487d90f5220e4f1c9e08bad23fe427494f8bcf1ebe38f470288089cfb00cc73e80b49a7300bc04b80b49a2b3fb4915930110b147ae36491eaa48b218c364876724d2203a9c1c1a1270649a442c5273a60a1a5c9399244a67f41b418890691d394c760d0931d2705341e9248d07252d44ce3cc8e3d1f36430a995ce8f11be139c78d8851250238bc02d880b0d9e1f64914526b9e4645cc2b2926aa5c31e2c8b9853925c13f4683e91729b4b00bc0578ce30299382e76a886b018e408a992c861264a00ec0f88f449e030d341a78ed4a73f3d1c1bb816f273d3bee14a829b208d4e469ae8033053639a27cdcd2111be3e6a970c78b0e621cdc93492811e3140263c593d110c63a3c78690c322e649ac29992cb0f9a1e843d192811dc54b2e39891fd250238bc40586cf1c724b2c75d526b90d2215c93581bd0d9e402497050ef91be2142992c8610076485a760cf4706ea218c6ee93cea7cb3d7c9f28e3c9d3f0d241a38ed4a72f4e5c37e526b90ae3a3c45281bd1d76016402d805510a2237c8b99007203a338c048911f027640b476183bb24d54e2e366938aa5c3215c8af92e1200d4bfe426885a9ae735cc97f5045a15a439a819d0411f3947a623e90c69db74e5476c8edb142e4b5490852199dae3e5a914cebb10b14a862e192a0a1774794840504b908e1cec32691c91c39))))) (q (q (q (ReplayFast.packedGroup 6 0x38447068e5d0066431481b907d1a4235746cf8faf266e47541ea83d11d3a3a946a5906d24054eb642d84d30afe4eb294ac05925293d8e42d85731ec5433642a85bb26b20ea42c090c51b5a21427cbc85b0b7621543c58581227e36b478d88511f2e387a8eac859034e40fc71d91d5219943d6434840921e947a628c88db0a3943d642d90f50b02215287ad0f510b64d642dd8dad90aa13ac822c78b227d43d642d88550b66160477e885121ea21a49ac807b00661e2c89f8d2109ce10149e888631e2a016c367931b2242218494086971c3d4a663629298a78f13343668443098145668ac8860a1eb43d482e885b26b221542c084eb0f1644fa7cbcfaf218943d6428905d10b64d6442a858127c61e2c1ec913f1a4201ec01993d110c6016c98d8dc710c135ae42a84e71ad54aae80783c5101535066a092aaa6a33a149a850559c7a4c2c82a5103a20631526e4cfaf053a37243824ed79dae43d47cb93c71dc22eb48224da99b5236b48ba50efa7be200a894c68726164e567af87db1011441623e846d22094a267368d7122bd4c6601a93189a1f215c9598fed1a1e490415e82b725570a549555359a6b2215295cc5ad0fa6203a98ac6c90c964c52887c86317ca4af4887502990b221a43e99293205220243aa87630dde4ae49444ed99db24e5297ac73125e9456632691231c4e456446b9128a0534a4c7439028a7c3111c2c68516a0ef15ec83b4e4b8276392a931c8630ece498a822d04527c14bfe8659296a6b34d6442585c325fd36f66de8f96a7c7216c2c08efca08b411473052ffa5fe1d7c9ac53cf90b6160475752ffa5fe4f3c20a885aa79f4d6497f93cf0b0214ac20a8eaea79f4f3c97f935925423a3c9f18e710c96218c16090ef23d244e423a8851066a406a89ccfed1d7644ec1e98859227217246b7924910ad47a62c08f2d021a4eb29f1d3cf25fe4f8c9ac4d0b9a164332825c69720954f8e2c092a100763a3c29591ad27c6173c2e5885710b249240d38d5d1e1a350c8f453e3880a21a29e7d2ff279e105442d51bf8f3238726ddcf2d021a46429e7d3cf26b214ac97f8581082a3aba714c1a726454f3e9ac88610c9a14ac9e7803d0066214446f851508561cec34b8e28a79f4d64430864d0a564bfc9508e8f279e02ac7d784110e761e1c70e8405103621a29e7d3590a5616048d652ffa5fe043442d8581279d372e71c858d1b9636ec40c91bea79f4bfc086885b1e5a4eb49ac52ffa6b21d7c97f878b26b24f3c43493e30b02103442d53e38f16200c364886309621b3c40592a11d1e3fbc430803b27c63c340558d5d0f82387c14c873326563d949c1885924f24dba9f1c6c910c612c43678e8f10b643bc75d885910b61e2c9d6852b0dea3abc70f93e2a79f200c364886309621b3c9e79229263a216a97fd35925423a3c95a886125fe1544853840b10d247fc98e875f279f202c401900f0d9e1b24975922910c5429e97f858110b5440e88190a6a4533a3c40590ef0fa648a297fce8f25424ad4430935925fe215c3c593cf081621a48ff931d1ab61b3c3648fed10c61d7c946928f21de454a6adc75f10054f3e9ac875f0f16200c258880b0d9e216c7479359279e218c8778ebb10b21f4c2048868a1df016c8778d5a9ecb068491551bf8bc23afc8df85e2a7bf1b3c6d88ebaa5ff4d6497f885b081621a43c5931d25d6403c3af880aa5ff105c9ac840910d2173c2958eaea7ab21a479d93d4a6b34d6485088b110b616cc97f93df0b0246b29efd3591162216c2d992ff06d205cc0b7836321424a8474793df080a104443485811d5e3dec7b285cb10ae21640d38f0d2196492443091df0f161f1c3e0881d102a1cdc78f8ebb1d0a3a3c95085cb10b2069c865924910c216cc8f588631cfa4a3c42887ff11be11b423e8e32a49349240479296a7bf4d64458885b0b664bfc1b4817302de0d8c85092a11d1e4f7c2c0878b25be3abc254935d1eae218c84688571cfa3c3442887c71c3e237c6e388610076492492380ab011e0a649208d331a2a4c049358858a11b216c2d990a10b023abc3c585b31eae218c25485811d1e3c348468e1f0aca4cac8b9535d90b616cc85085811eca215c950878b1d1e3d5c7868e7d0f8e21443cc846d08fa4f929efd3591162216c2c093591162216c2d992ff081221a495090a11d1e4d6c75793df0b9e21641d083a90f1602ac9ae814910a23a9446f8fd0a6b34d6470b810d0b6e216a70bd35920ba16dc2d4885b10b23cbc8a952859bba4a12709ce131c2e456a9acd2a11d1e4d64796810d0216041442d92ff240e10144348db92366160442b902b10b23c8443083110076473c7cd91fb029a3be47d780a50f163f448bc4ef98276346c430831110b2069c4698eb71df205fc43580c71ff60f0c1db83b92082478c88f4f21a40e4d64086840510b610442c088d3267e043497f8f2d0d2e3c8443491ff10b616048158859034e36e442b91b3020a042c7cd91fb0f164c148618fd11e4647246a38ea52002192469781350146218c93a8e0aa40f4d6408692ff10b6481c8d985810f164cfc7cd90c324e621a446a920110c200ec0a68de110c6488c96c8ddd10ae44846fd8f5f2616420a6f0c78b27a146be73893aea4031e2c7cd90c31e5a1a5c9828f751e4647244318e7106e63774199832d22423d7c3d188572402) (q (ReplayFast.packedGroup 6 0x21542db8fd309a64cbc831886910ae05c47ac4f97a72243bc3af852b10aa16dc42c869f1f2e0a6c14e8295238e3bec430864d1b5a48ac80592b326c21b3c7428863268640c428a9125016a0ae469085ff1c7634247d54f97a1de210c42a85b71fa6134c7e0903f02e207b29c8c78b10a93ee67dc807b20163fb46b49390a1df40848778f970ebe14ac42188550b6e45f43c585811d16348427384eb1e322164802c8550f1640144308faf238e3da49678cff10c53c6642a8e8b09ce06840d393e31e32200c25586cf1f5e471c7b48e3924a93a2e70488590a3a3a2c2818f309c1322940d3913f0a2a200c7479350a2fb1d7c42188550b6e45f470490691a4213ac428830f0066052c0ec8e770b023e36295935b1f1a3abc76f91d89cef0f3473b51d986c23c22834ce0922fa43bc8348faf053a21846d6829505363e5c3af852b108621542db851523b23a1472c90d30e6a455c42891230bf601ec43192c1237215cc42b830f006640dc8978e3b248204a46b88e6d22764064746915d1ade4f6497e832b201946e629588550b6e1d7c4219369207a46e40d48eae9c131e2c42a51d9a2fa43bc8348faf053a21846d6829b1f2e1d7c295884310aa16dc28a851d23b23a14397915922462144704876f1c4e38d4712807b1fca00f405a90431cd2447c89d8d651ace4572821d04310ad45f68778faf053a21846d68f970ebe14ac42188550b6e21640d3917d1eae202c4018863254a3a3c03d885109d647a48ac92c3228238e48fb52a58d9e21549ef92a51d7545f63c58854a0d321543af88430b6e41a43c58854a1df2154877878b1f2e210c2db917d10aa16048e380ab00763fbc430517d90aa1e2c3af88430b6e41a2877d0ef10c23e5c42a85b722fa4ad43c58581238d45f68be88550f1645928bec85510b206849d650efa1de45f28b2c8550afe4a843af852b108616dc8b281a9101645c42c584d30bed43be42a88430ebe16dc3c5906990aa15fc95093ad09a606a40d08fc1101641a442c517d8a5621542db8f97218a21442758fd710c61d7c97792c310861e2c2c091c7256a02c48be88571c5a21640d390eea2fb1454742885525de026c04792411d7621648ec869722b13e5e295884310aa16dc79688a927c533be01a8e989b5b210c326936ca19b41f442c539b90064e6c40750539c0a414a6afcd5f01653cc67d78f68a7373c4c1f55105a20a2142834c58b22e141d629a8de720e9393636783e11005379e3d185351c7946e642191b89def3e3c7be832b21293e362d08f8ca5bb4b7477b5079a0f23bda766cecd1ded425e79188152125459642d85850b76459277bcef71f4e425a741cab11d0542662d687db1009343e426817110b54efe34f93be9aa316b48ec4cff8b5a1f648f55319a632218a6b1c5b91ef5357e6af8d631b8145ae4318e7112020dbc9a18f44a0c714ac8314fcd9ce23f32881d1031cd540661b58365203139a605a8e6922d635c48ae5091814a0eb2731ce63212137ce3aa928123fa37ca7bcc1c51d3d44b626a844122594566430872f22b1429626990a4a5bb4b7443450479b1e3d126a6c0ab1aba44f46a69046a78b498c4304ed3861e3d1c7e2803b1da54c967a38861053a3f141969324a78700bc05552df8b764b7a9e0cd7f20193dd67ba8860a77f39c437d53bd8d9e1b2478a8862a713347c6bd9388a7773a347c793d49ddf39c470753899f1e38fc17d836ea6334c644285103a2064e22741ce831ddd43b674190ec9ceb39d454d53b9a7722a6a77acef527753bce77993bc9ccf399c9df4e659cca4f02777ceef278543b687693c29ddb3bb49e250eba1d64f12768cf391da14f7e36693de9c17382c42951a5a34a45328edc82d23b5413e8278f78a67f160499f5195a32a21a2894c905225147be46991eea71720c49c54cfd99fa33fa66fccdf1aa14c5642493149b9738046e54d899b12216a7d6cfad10ad4a560859294a5871d64961515da2ba21a28d1d03f234543d67d390f4a5d73abc8d692eb207e343a975c5c90b463aba82dc6bb20b6124295dcbc5213a2ee298ac69d262942a685493bea7333d3c9cc92bb21014bde42b904125ee38fa810d021082e4baa8d8d1b12132379a975d2eb1c9a41a48108fa726b221542c185c3227e4e6c273840d10d23cc43cb8d9e9b3b2aec9078d9d241236f2975c78b10a94a5e21f85010a2d4aae2e785f69c9b105481050d78a3a476486b532f8a564cba834d0690b86215295bc09b256d41a68348855204239340868fa726b23a1c955929703424bac0ef90cd0b0244fc6d68d2110a200cc862814b1f5e41b474e5297a0d23e9c72690211d0e2164949840d10d141a620a9020a59f214402d91d09c9b1e2c42a4f7f91de21542bf8f03227e214469080331efd4a663479298a223444472692cf17b54d8e29d8858a043216c7d390f520424d6442a88ef21423e9c2c0913f1a424d8c8e7906924ad351637086470df940863c58854a5ff00ec0d3807b206e4bfa7e3cfc72041350e6a18d4500fa4a5a83ad30b0f8d3e9e207882d10d143d642d90f510aa16cc7d350d7a1ae41d287ac85b10aa16cc87a8f2d27c543d642d90cd21e9379e9de8de719dd4f3e74286cf09663aea87ad0f510b64d6442a85b31ec64f8c9e785812736215c796903f0b9621646d6878b1f2e21448be913f238e) (ReplayFast.packedGroup 6 0x377481f830f108a4ea41d691451afa39340519000a753363c42a85b721de0c3c14e829b10c242fc93182b7066640040548f44a5ef216442b903f061e16dc76083e706620cac1e591d31a3e3f4497b4f6990ae21547cb85b721de377481f830f108a3b7c2e58f6925e621449d4886327c247aa9d4cddd066a4ea44054f699d820f2c7844ce9a07e4bfc7cb830f108a21542db837519d217242e788690692421c4288f691e2e408c1c283ed07de042c082885521de471c42c830f06da0dd469a8f0322e6369429b886b018e3ff48cc81a701ca33ec7688cf31eae40348d0886303fe35fc71d91170146467a811cf171ed204147968f97061e0dd467485cf10d2421c42888550b92216419d90ef06da39c497f88450b6e0eb46be803b005e341443080c70d2e4a649b691c50dfa1b3c8119173218614cc7a9931e9e2f3e5c67485c910b2173c187884510aa16dc7b48f2d25fe43bc1b68e710d3e0a7477d93bf1e2e4db443086cf0d8a45cc86190230a663d4c1d2931f9be639dc6e04f699f2e0c3c1ba8ce90b9e21a4843885110aa16dc97f85c910b2471c877836d1ce240fc4228f6920021b3c98f8eff070a4dd4074847501c23ff42b05375908a4bfc7cb885910d20c3c1ba88550b6e43bc843885120021b3c8e38e291eae3f9c431932522e63dd629991cb9e1a37ca77fc6cf108a37041d683e11e1a20243828e010dbe37ba7b4c8550b6e3e5c18792ff19d2172442c91c721de0db473888450d3e0a7414a936d10c23aec71486cf1fce45cc2998df299d33e5c187836d06ea39c481f92ff108a21542db885725e621448778ce910b23da477f838710d23f448e58f2d25e2061c9e08f7510c14f068e38f031d6d3dd642a92991eea1a148618f109eeb1bf48618f3aa39721542db91c7108a3e5c80086cf23a202c405b93130076472a77fc85910aa3e5c8778857061e0db41ba8d3525fe21142db83ad228a474404890010216028c7e48d7d205a05fc79c8d95018e4662800c8550b6e471c75d8475227d3da642a90ef0b6e471c42b88450d3e0a7414a936d10c24a649318f69070e21a47278ebb1e5a3c5c8618f3a9ed3211434f936d10aa43bc2db91c7207e3da47e880a5200133a642a8f9721de4bfc2db91c7061e0dd442b92f310a247ec1b68e71207e211476f85cb10d20d2419d8ec3075a45146be80a323a2024401c8f0d1a0a4db4674928922760f8c77f4ec390d20cec1a4885521de16dc8e3830f10ae47ec422869f053a0a6c9b68861217e498c94482b7252a3cb408280a91d863dd40a593c11e894bce81f8f97061e21542db803327323ce419d8d9521de21a48b985cb1c5621644528fd123314bfe3c58854a25b10dc294912c9e7f499479f5271817a49c298fd00f216a2022682c36d06ea341498f500581be46629d6ce9f1e8d474604d808f25f649049b84f699d76215414d8295217e38a415b9370a17f215c88f900722e53bfe7ab8cf89eeb1a7c14e8f74a28b401c8b94db790a211b42b08db72289386674f939ea1b33c8c29d85311d5235e290bc861006e07cc90b5253a4a605428d7d1af21b1411e1b6836f1af6411a8f6c7d723d93a762c0878b1d3a387c70c8e40a1df348427590c7222d43561c381bd20013d2622391730b22145a799d2b51e663d2294cc47d25314e569ca90d49c9f1b3c92087051c9e3cea829c8630d7e414c4074fd3a01e0ecc4054f97908621542db8f970f1616047e98d2109ce13ac42890ef1fde218477f90bf1ed233fc431805b238e474277fc8551fa613ac42888431f2e1e2c2c08fef10c200dc87784e71a4214ac2db8eff275a471c80280aaa1df21547e984eb10a2139c6908f970b021e2c877875f0a56210c2db88591fde218401b92ff25e64b3c43191eb0c961b2485f810d1ed24dd49588feaa17f215434f869d217d4dd642a8e851ec240840b88e3926ea3c6c88a8856a5e721542c091c6a5ff21547e984eb10a2210c7cb878b0b023fbc430803710b23484877875f0a5616dc9f18eff275a358c9de9121101e471c97f92cf10ae218c32591151e3638dc7f5905103fa4bca7e9c8550b0214ac42185b7235a21542db88430ebe1e2c7e985810a563bc4367880f0a3a16448b94ef19de221542db878b1abe43bc9918fec9de33f4c42a85810f161d7c29588430b6e3bc49ef93910a414c8e42a85b70ebe14ac74285149abf21542c091c69fa7210c42a85810a5616dc8d688550ebe14ac2db8fd30a2a4f7e42a878b0b0216dc257913e9fa7210c42a85b71f2e1e2c3af88591fa614ac9ef91210b023fbc43090ef1abe3fb499182c110c64c5401d8d5c9fa721542c0878b0b6e471a9c8c8550b0e16342b084b1101d357e74285149aaf355c6af4f97a0423e5a95bd2b710ad3e5e42a85810a56210c42a85b7235a3e5c9c890ef0ebe14ac42a85b71fa643148e38851256a13ac43092631b6240c47f6925b21924f1a818c6cf058240c27e9d0ef108621542db8fd309a63f0481f817103d93e5e42a8f97265e0a747d788611b5a4bac7dc8d2109d621440198dce9f732184877875f0a56210c42a85b71f72214496191591aa14bae421875f061e4e4442a85b7238e43bc2958efd25d634842758851277a00cc818880f02963c4c7c652eb8a5621542db88431d5e3b7c877875f1f7221449318db125d54cbe7cb90ef1086))) (q (ReplayFast.packedGroup 6 0x40b60538091205a3f22938d00722e537fe18788551bfe014c019813b227e421495080b49ef30a74430829b061e215c8fd885521de421c42892631ef249c2979cf97061e215c8fd885521de0dd41b68d3525fe340c7388fe9108a16dc81f92f310a246b48a288690b9621647e892b71a8a2184992803b2782218c04790ab1eae0df48ea4d4590aa3e5c87785b725fe3fa41878375207e215c979885106da39c46818d3523f646b48a288690b9621647e8926300aa3514082902d25e1351697f8fe910ae4bcc428926300aa215494c90ef0b6e40fc18791fb235a451443485cb10b23f448e38e85108a4dec6a28db1253602c40558091007a3c048138db71e463cec82b87d10fe24afa6a2c851253221147868d44a28b0c3c42b91fb10aa43bc19d8387075a45146be8091278b00ec74f93c4a35b214481f8fe910aa16dc8e392ff1d0a211434f829d05360a549b688612532498c93888691a8a172c8d68db10a3e21643b19361034e430c8b98f3b27ca370c3828d9f1fb61fc4762527180aa215c42a83491d3e0e1c842810524e242fa7f4c78b10a941967cb836d046a0154446884510aa16dc6dd837507e20fb41f791a120ca3fa471d8f652322134c05a808b011a3a7a832c02f014e34148b180bd20c9351642885d50bce1bf46a28f3b08da3f1a97fc84510aa16dc97f90a1242a4d6c0b892df1d5e13346748ddd06ba4a248e38e4d1d763fb442c8e771dbe4f6a944c78b10a933a64228f9725fe4b7c26688550b6e05c4850929b1d5e05bc90a8ce9238e4ad443092890b92173c42c88691d761b3c92084eb24c60b044018f7590c221547ba9172a4833aec4288033016a35747148f5710c64904684808b1d5a422c7da8f7ca51321542db92ff02e2428494d8845242a33a48e392b510c24b7c266935b10ae4a2442c8ebb23a202d4058803302920a544288f8724c605ec920528990ae21542db92ff02e2428494d8845242a33a48e392b510c24b7c2668eaf02e605bc9ad830f1dbe172c9448d41202a214427592631fae42fc14d82bd075a02c467c913aa02b00cc81b9015218933a63c58854a5ff211442a85b725fe33a46dd91cb1c9a471c87792971d8221648008ebb10a2449c01981a1271a02ac77d80f69d83215c42a90ef1c594a5e42a8f970b6e4bfc8e590ef238e39344228ce91b764e64428900110b237742db90ef2732214494b8e4d061e21148b9913f21863c0c23a8f331fda21841f3869724c63b049ca92fd1fce202c9db8333065a21a42c88f45208237dc01e8eab08564cd426393cb8dee4f2a9ccc30f1bfe00cc09f813527323a8c6c78ec0a397472c434926510b221547cb830f25fe33a476d90ef0b6e471c1b68e7106ea21146dd9173227e430c29b92a11e6621846c5900108fa498c36782c1257e37649f24d8b90aa4a8442c830f10a237fc01990c51b1634bc0a580b51aba47fc77d93b51c523aec79c8d951eae46644318d17211649028e5d26510b23e5c18792ff19d23b6c1ba9087108a21542db8dbb21de214480086cf238e3c0c8b98f330a66218493182c123963f9a932c85525fe3b6c8778e2ca0e341c472c92649db73e5c187836d1ce2211442a85b719d236ec97f8857238e3b6c42c937b2322449c2698ebb1e66474443080b5016200cc34f829510a24a649318e4f248221a40bd90d49db721547cb90ef25fe16dc8e38857061e0dd41b68d351ce221146748dbb1db61f4c8f58863264a33f47539299218635e479d86970e0a1e647af4ea790aa3e5c18788450b6e4bfc76d87d323d6218c9928ce91b760dd41b68d3510ae471c8778cfd253239c41f9833b06960fdc34b884526da21542db87d3238e215c6dd917321863a9c8038f3b2082474441587051cb2400493d913a99fb4a54187885510a237fc019813b227e4a848ff9037016a3574920908519fa44ea76dd2ff10aa16dc8e38f97061e215c8fd837506da34d4738884519d236ec434908706920e1c4288edb1eb2464489384d31fda402c79991d11ad2218405a80b11a82498c01c8ec3248207149134edb9f2e0c3c1ba8869210e214442b838706923e5483c8a8f241a4ee48748e831dba2ac442a90ef25fe16dc8e391fb25a22c841b68d351ce221146748dbb19222c24781913f21862c5c4f18f3308ea11f46e98f5d23523b6c4308bb7142e43f45409263225a2a5c94a8aad18a63bb45898f9921f2397c55d93cd161e442c87d8d9d1cce3994763909d22224ea499a81c50366131c43592bd16e23abc7228bdb2426149c5d6905f211e2f048788ba717ae2ef477a8bd31de63a4462b90df07c60b041d6913b05360a5406480c11c75437e65e8f5721be2f9488153a990aa3e5c187837510d2421c42892ff21de16dc89f847522e6215c1c3833b238e0db4738884519d236ec7618ea7200e4a241d6904106fe447a674d2ff1f2e0c3c42288550b6e40fc6748ddd238e43bc72693a90b92173c42c88691fa647bc7ab8ec11d2a218c1ad8d8f06920d1c75d92950666339c0828f45005e382c43588a502b245cc29b9198a3df0c3c1f391ef1a4a347c0a953a990aa16dc97f8ce91c9a3e5c877903f108a215c7b4885925ee363c97988512752361c7e8900125e204d48208ea306664dc2726cddd0d9e0f947f353a9a5fe215c42a8f9719d216dc8778f6925ee4bcc4288d8f10b2) (q (ReplayFast.packedGroup 6 0x4d0c8208fc8a4c7215c187838724c601647a383471ef24512931c86324c63d5c43083dd053a0eb27b4c8550b6e3e5c7f48d0310ae377497f8e8521de0c3c6fb8845207e3da442c92f71b1e3f449ab90ab066a0ccc4058e3f23a6403c0ad90051a3d42ae42a85b71f2e3fa4681939910a23774187884510c6498c7ab86c910c20f749a1829d21564f02681cfe925fe3a147cb830f108a21542db8d03214248549ad817102de05cc757929b238e4ad443092af10d2173c2e588571b96216469c888d00aa016c94788510ece13ac94c851f1fa2370c05580b1007a0524048809d210a36dc752939f1e02096c69d8f3b1e4644d482b86070fe61f448a193e51fe637148b386132501370e42a84eb10c21a7c8b98dc323b54abe7f488550b6e3e5c68191c7108a4854850817125364ad496f84cd1d5e4d6c97f92af1ed6432c947885500b6214427591c71ee9432e42c92b510c2211442a85b710c6498c7ab86c90ece214485a81a7268643148658d5d016a0a6c68552afa1423a14187885510ae34e41c392af012238646e5c8630d921d9c6e5934301554abe9578fc29b9747ac36487671b92403c6e58f609a073fa497f8e851f2e0c3c42288550b6e0db41ba8e711a0634d48e390ef25e64d846dd8f33264a223402a805b1f8a08e411a885125323cfc4348f7f1b624f0c05880ab0f3600f46db93d51e7635e41a78771067e3c047a590851a2e02540458d131a32024c807907f2302468429b90711c7646640a9913706fe34749dd4db190d24bfc02d8851111a3e5c1879325108a21542db8dbb21de3fa48e3869f05360a546d88fc91a5e02d46718ed50116344c68c8e3b1cae46846f7900f0f524c227bfc8551fd24d8497988450b6e4a847bf90a49b632114434885500b6214494c85b71d0a00f40178db727aa3cec78087051c923d7c3d48f4b0fe236c428b8fdb0c0a44aa79fc8551f2e0c3c79993251fd24bfc02d88512532015442285b726c236ec97990ef238e0dd4742834b1e7e338401e802f1a0a36dc77d905b01620254781879b1e761a5c3e6882b240a4192781cf97061e4bfc799805510aa16dc7f4836d238e016c428884526c236ec79f8ce125e64c94877823504722234781505b908a3e5c42a92a109a61a6482d93129e070c3c0178d0510aa21448e38f0322e638b4058853310b2370468b8d190d2e457c6f98fd29df73e5c18792ff1e66015442a85b71fd20db41ba91c7108a4d846dd8f3f06924bcc69a8d03210a02c49508f7f21493cfe7cb830f06ea0d2c42a8f33264a3fa497f805b10a24a6442285b726c24bcc877869f1e7e430c8b98f3b0a661e6c41587cd20cb1f3c8fe4f3f908a3e5c187836d1ce23ccc34f936d052a0a6c9b092f310aa43bc1ba8fe925fe3cfc0538fc919c638b474f88591a2e022c6898d191c7641941dd915e9e7f4bfc799805b10a2211442a85b726c236ec7f491c71e7e4bfc79988451f2e0c3c1b68e710d3e4db442a93251fd2016c428929925e6015444685b726c236ec8778e85005e341414d82950d3e471c42a91731c5a14cc42c8efb2456070c8b181a7059e1c1435d8de71be61f3440585171c7247f279fcf0301693cce42288550b6e4d846dd92f31f2e3fa48e3830f06ea218c7ab91eb0d921d9c9a18f3310d21f4c42c81a71e7e02ac26991cd1e5e469279fc8451fd221542db88631eae47ac7cb830f06da0dd49b08dbb1e6621a43e98859034e1b2473892ff1d0a1d9c8288e051c6e4d0c7e4912525e6471c34f829d05360a546e4936d262621849158813016a17ec2fc91d11e7d3cce187908710a23c0c9318f3310c14d8697988551f2e43bc7f485b7238e0c3c1ba836d25fe3a142e78869210e21449b08fd7235e041474f8f031b4946be7cb830f25fe21542db8e851fd243bc97985cf10d23f5c992869710aa16dc7cb8fe9061e0db41ba91c725e6173c434908710a24bfc2e4885921de4d846708e851fae4c948d782350472015444688451b8235f2670cf0301553706187837507de0fb41c28859005e341405d808b234238ec1cf91369afb0c3c992837510d20cec42a90ef075a35f40178d051a3237047e991730a6637ca8d7c8550b6e02dc058803d2542134c34c84910ac615827ebc30f06ea421c428836d1ce2211443191eb0d921d9c7eb91250bce182486191aea6c30c3c2e78869210e21442e48859207e21548778fe90b6e471c73892ff1d0a211434f829d05360a5477d936d10c2498c9b0810501c602a40528e9f1f9233848b985371ffa467c82c536190aa218442c936122e6069c2b285331eea145c4058e3924dd4bce42a8f9721de3fa42db91c7061e0dd41b68d3525fe340c742884510ae47ec9798dbb1bfe2144816914510d24f14992805525324e9c0488f01273a430c8b98f3b23123c8c698901ca74f214494c88450b6e02dc058803d09a64e9c6db86dd1e214f1618788450b6e218c93186c910c23ccc34e9312a28b0c3c42b91fb06760e1c8a283ad038a4f146be502d90aa16dc7cb92ff1fd20c3c1b68d0306ea34d48e390ef10ae21149798dbb1bfe21448fd829d10c23de4434929924c6015481692711a6206ec42c87d321b2430c8b98f3b0a7a14e481d92351fbd49c642a8fe90b6e43bc1d29270a1b33c8c6bc90d924393f6e428929910d221142db90c322e63cec6e18fdb2311) (ReplayFast.packedGroup 6 0x215497f878b0b6e471c4229367242a348427584e710a200cc7868f9d1d3a04fc09a8e5d1c7e4cdc431805b27b94cde42a8d2109d621440198f9d026a04fc42292ff09ce1e2c2db91c726ce48547868e9d1cba38fc8508171253602d48e880910f8e431499b8d5d267e462c810903702de3dec757935b23d63d5c67f900f0f9e4cb48ea8f091a7e460a9b3d02126ce215497f878b0b6e44bc8b98533218644fc8fd88451f2e4cfc83b82c1066a4ddc94e836d10c239c498286970f4637cc8e48f5f1e2a383c882880ea0ef14cc3c588450b6e41dc430825f26be3b8c6fd8dd520e941de42293050d2e1e8c6f98ee2a25f47ec9b3885525fe1e2c4228f970b6e34848e384eb10a24cfc967805b006621848978ead02a241dc1018d271d7947ee9b3885525fe1e2c42285b710c647ac7ab91fb1e924d64202856110d214d48dd4f49908a215497f878b0b6e218c7ab8f971e920cac19887670d924d0c99f936723f64ddc8f5900f1bda430c8b98e4d1e5a04346dd91a31b72497c2b28e2b10d221843e38691275e39c41b7938924a539369b391fb10aa4bfc3c585b722e644fc7a48e4d108a218c7ab93770ece47ac3649011224a39c497f8f9710aa4cfc422878b0b6e218c7ab8f4906560cc43b386c926863d141b75125a24a41446f28e0520e93d2643186c925fe3e5c42a933f23f621142db878b23d60db47388f491e5a1bfc8e28e0121864c2a7a4c85525fe1e2c9b388450b6e218c7ab91fb26ee3e5c8f587670d924d0c99f837506da38b442c8f491a6a39c480791c7227e430c8b992a10a6647b4956886104ce4b6c81f9191098e3bbc43491bba3761f449854eef9ce2218c364878b26820cec1fa83f71dde4c2c702905320a2456c4288e8503fa4ed48974eef9ce2403c43186c90f163ec43e38e1f1dde1e8c7208e011c263afc6e887eb23861b9296dc86110aa14dc42c92db1c563ff467b8d2d017603344358f6d0166337c67280992736354c7b851ed8f16218c8f586c923da3fac6f29074a6ef069c9bb4f499e5e07b28fdc85525fe4cfc8bd4e37908a381471b930b1d394d9e42a92ff0f1621147cb85b710ae4d9c99f91fb2042471c8bd8f491e8e4a546ee8e4d066a0ccc1968fe71bf63a548208f450d8a47cc01e803b10c24c147918fad0146024475d93cf1d3e36dc82a8868a52b408497f8f9710aa4cfc7a4917b0f1621142db836d253a39c443093050d2e4a5479693110dfa37c48618f5ea52b21147a48f9720424bfc42a933f06da39c494e88610d2e4db43c593051e46096c94a885722f616dc8e391fb26ce486c95980c7017634c48039172a4372a3c42b920d27722aec876885525fe1e2c4228f4920423e5c94e88610d2e387c9b38fb10e6e486c55890eb16323b745908f5d21fa48248d5933f06da39c49b68a171db22a0454b8aad279a2c547cc90f91cbe4c147918c53176e096c7a3929522f616dc8e391fb25a232b40d081a716e22c2489f90c322e644a465e90a9161e4a848e48b411d8e442c4f184c709aa3e847d4921127a6484c90c909d175a44445e08bdd200e06f40dd8f2910d23b34698852720ce469c722908f2145401e42b8855203a401c09d809123a23b5475d4f4990aa215c97f8f97267e45ec3c585b7238e40848fd9367108a218c7a486c923d61d9c7ab900f2686069c0a5814d208e346c09f813b1d460dd469a92fb1e5a041408591a324be4efc988886b10c21a740638eb702fe3fea97dc13f1a363a8c80788550f1644fc95080ab016a4bec9eb90cea6cf215c42a92ff0f1621147cb85b710b2408499f91fb22f63d2494a8f4726ce0cd494e836d10c239c412d93050d2e3ec439b885525fe1e2c4228e1f10b23cdc99f85b7238e44fc8619269270a47243aa8f2d101e35446fb8f5f0bce4d446f4918d06923cd29b3d02125fe3e5c42a885710b24cfc2db88450f1645ec7a48f47225345ec3c5913f218645cc8948fb11c3e3fa49b38e590e6e21a4430833b00763d127a4c8630d9247ac3b38f570fa64d0c434814b029a346c09f8ea306ea421c7a488509fd34e14934875510154bfe810884510aa16dc97f8e851fd2340c6ee91c72732428490a935b02e24b7c9478eaf253613346e58f6b21954e667f488550b6e3e5c68191c71c9a377497f8e85061e21146fb90ef0a2a4e647bc932500b60cd47a38333065a3b4c4288e9510063d1494c86bb007a00bc6db8ee31fe639e443485cf1b7640a49ea8f012416392405d8605227a450c0d08da1279636e273ccfe91a0637747cb88550b6e4bfc742830f1bee43bc9cc8f79066a2114199832d1e8e3d14017880b201e39e49d68e2d10b2070c0ad80bb1fa246627bccddd0a2a0c3c42288631ef23d5c8f586c907ba0cc41958e39268645ac0a58fc9224a41448238d1b20e238147518d8d075a0a746e493bf10c2179c86185f9245e38f29ccc8551f2e16dc7f48d0321de471c6ee92ff1d0a0c3c422885723f64e644288f691b76498c4348f79264a0cd47a38333065a4a649498f4510b200f49bd8db723223cec9f284d324e202c40488f010f324622938c8550b6e3e5c42292ff1fd2340c42b939910a2498c434830f1ef24c9494c8e8521de0ccc1968f471e8a00f46db8f3b1bba0cd4949885920823da48fd80a724e23eb40dd8f231e0246227bccddd10c63d5c36483310656)))) (q (q (ReplayFast.packedGroup 6 0x3e2a889d1130a623aa29b5c5a510a939ce42a85771ce540860b89021021a4d9c9b59155229e388488c92c69a4b05c40f64deb9bd61f02822d04510a942d68208857207e42d42e78d2524f9433629e90cca4fb410471f8857216a49f2918c29d246137e637d8df90df93886710933310aa215c42c85310aee1e2c8b9533390ae4ccc9c98859107a2154298878b0aee38840b884ed1e9a3fa486287a121de1a7c3e35393a66605c48109367021a453a999d36710b535565d68d54a4631934430502f8d9a40ba862c10d218a21526cdc7d3066a37746cd4db59c422012963ce21101540be71088029b3738844034db39e4a36ca6c9cd931b354b9637692e4a55715ec9554d639ac6216a9a9d05d26a53f667108fd8a67f388440753539a4244fa9b5d36710aa06849b552a188de4a827a6c8551c423d349a992a1a542214a9afc78126bd38862e188549aeb33ac7578d75107e17da6bacd7510a9422669090889aeb35d475781711c421e2c99f917b227d35d66758eaf109a3bf2710ceaf19d6388441e8efc9c430c3c0b8885522f64d9c71093e31d5e35d4928886310a641ec817885108864b1a817c30f02e217ac88d8fd50ffa461c82792e9205e36d434792309aeb05c47578d749c433abc9b38e2110c617ac0b88853061e4f8c963844310a2446c999924d0d2e4e4c3c58854a7c721542c093e310d23e9c6758eaf21ea10549e88e9510c61e2c9998853101213342fb92e3103248cc42850f590aa16046758d6321ea214a919d23325d23ebc4308311242d4f8e7d38ceb1d5e10349b38853099a4f8c42a4ceb90aa33ac6908eaf254616043c5913e99d73abc6759367212a00cc428933325c54256850814b061e4cfa951c84d254614ac8508eaf10aa160484a93330f164db49c5912124ae39c49428868a12b21542c0884d25464d9c3c5938b24ae21a4429847510a2353c2958405109a33ac8508eaf212a39c48c88863210e3d1a84ac40521293c2e7388f0a9b7310441878e711e173f547859134a7174d9c9c58852a12b14ac8509134a5474a8c2c08854a5473abc675869d254642544318db910ae0c4401d8faf1f961a5c3438fe326ce21547d7885324a2377c7478f8910a23adc72b81f9223d3f2e6758eaf1ce221349b391909b7314ac85092a3239e42544318855062200ec7578db91f96411c9e8c4150f164f427e5cdb90bde42544318ceb1d5e39c49b3919190a6112c9734db99d5e33ac42a8db910d24284951803b0a560c440a691cf212a218c426868723223f2c81f88591ece4d9c4298ddf1f3e2144202934724fa4ed284ad2a306223ebc6758eaf26ce1a5c34392171bbe2142973c8530d964b9a951c69710c1377e429885508ea377a6dcc8351b71377e429885509d6110c6ef907aa18b43149514d7590aa43bc89f4f7790a6112c7bb51b7a36e35d484a5135a08e052a675c4cd26ce214a972c6dd0de24b926cdc8631b364c5c675913504b20984435536f8b564dba6dec201226f020489b4d5597862f046aa8ba6a203214c3658649089642e2819c033276a40ca8b4c7df1f154db69b3936d10a536be2c08854a183430442c4db38dfa1b7442c8fe11f1236ca999d367266536ce6d98daf092645a2741c85925aa43a474151c1866a47027ccc85510a613ac2218e7b0a3e163c80b53cd89d639ea9a7c8531c7a1af49a750eba3563b6473a8ab121d62a0454b8aad279a2c547cc9101163e2c4485692d11b793a0e59f91ab1db239d47418ab121d62c645408a97155a4f3458a90ff21c242a476e90f321c62c3c8808fa127a62ec487b92bb10ae2c84968920f24223b5a8e3c7a30d161f12955c83525554d1e19d832b06e942be42990af268d4c9e993904c9d5f16cc42a4fbb88123eea990c50526414aee5d892baa64f41bc9938370a2d314ec8b44f979ce219341b652ff9ae60c1c8194d7b829605346bd90409b7b36f4770536790aa16049b353dd90a204ac9ee4e9590aa16049b353938d9a4e4c74a5367a6ce428442a85b725fe05c47cb88451d5e1e2c8e392151b1245cc2b28f0d0f8d36267cb936721424bfc42281711b12216442a85b71ef63abc94d8f6320424b7c3c591c726b6485427584e7266e21440198f57034e47e49a693bd1aae218c71491eb0ece3a147b08e391e363a743d086f91d4241447118e371b5246f27abc85509d634849b388450b6e4b7c3c591c71eae218c9678dc710c13e5e42b933710aa4bfc3c585b7238e4b44590884526ce4d6c90a90a11f2e2c2473f913f218645cc95089e323522a3c0b8816f02e648349dc8abb16e23abc7bd8f0d1a7243b450b87c71c3e2c5c76c8f231eba2a0480e8fff21fa2a5c0a4814502fe026c048808f21c62acc8758b131f3243e485491d110c22ee49248d431d8e395c7ee8c53242248647d293cd161e442c87d8d9d27a6484c82a91d5207a1d8c6df5055995a215465e8f5710c64b3c23e8dd320aa443c96e51d190aa4bfc3c585b710ae471c99b913f254221149b3921522e64d6c78687c71e4640740a480ab21423e5c0b88eaf1ffe47440478091013605fc09a81451c3e3ec469c8f7b267e4d6439b926910c6382419a8dbf10b247540d38ebb1a9a401c6a5939f1f22492a704c855108a1e2c9b38dc725bd36fe6df903ca4d345cc850885523d61d9c807926910b2382483e90d6a66f) (q (ReplayFast.packedGroup 6 0x453c79d86ff1ce23f8c7c08d8521724e4c85e8e852632347c95450b99cde466c71f8d2b1b25453e4308f5510c648cc72b8859035a068c7d780af223e0aec8f1840707663d9c42a8f4d1bae37648a790b9229639c491f8fe31ff6466c69481811e11453e4308f5510c648cc72b8859035a068c7d780af223e0aec8f183b31d0a4c6468f92a8a293216491981a327c63abc43481711d513ebe7b388551f5e1a7488c8e03107a1c026fecdfd22914aa6431886104be36467c08d912551454e0d193e3035a3cb49415119a5423ebc84a523390aa1e2c41e92c8a6973cb434b8eaea5d31e2c41e92c8a28f1a5c3268704a12b461c84a91469e4b20cc6eb8ddb1e763d9c9998e571bb23c949a78ff125d21a7c34e8e8f10a2218401a934aa32b3d9c6eb8ddb1d5e46543804eaf90663c928b7d25722dd3d567aa885b1d5e48cc426911922a53d5642a8f55229e43fc6ec8ddb1ea2395c6eb8f4d22424f8c9aa90a10ece49fc42c93d1215e45bc9428f2d10a245547e7927710d23ecc28b9169106613f42a3854d260949fe850912127c63d540d681a322a142867a6914f21fe1d9c8505355a2423d347aa914f21fe375c6ec8ddb26aa42bc42c8f930ece42868508514a6ab05c48908f4d1eaa453c6ec8ddb1ea2375c7e78f93270221a442c92771e7620cc99987df26aa49fc8b687af0f661d949c786370e093e4e9f181ad034645427e7d3e31eaa375c6ec8ddb03663bdc9c090af10b144867a68dd91bb63d443b391209eab3e9c42a84151ea9453e8a788551f4e10547aa514fa29e3f3c82e90ff1bb2376c7a881b3035a49dc434885922d245bc2a588549f9f453c7e78f930ece41746ec8ddb1ea23ddc7408e071fd236d27c9c17127013f3e8a78dd91bb6375c0d18859215e05c49c0514f9bb2376c6eb914f215e21640d693e302e245428a7c8551e9a43fc6ec8ddb1ea2453c7e78f9310b206cc8b788690a9645a28b7d33326d645ba982d30510c24cf601a933d25a54c1698291f520714bb63c592c89fd3154c42a514ba2963fa48a353d1a6664f42942cdd91bb63d4499992a3250a43148b753d1a1fe37646ed8f511bae42bc9b593d122dd408632690209e874f8c8a84dd59bae375442a8f8922e13ad69b68eb51e864bb47c44f8fa1de215277bc85b03463aa26bbc8691aee4d1c18388691dee3e3c73893871b054f367a690c5279936062c991869bfb37f480b52c9a5924f8c42d50afa6d643fc85750999f4e4f8c8a84e81a1fe411c8a550b7a4ee42dc93f514f9e5a453a6efcddf121a3a026efcddf213134a66948d80a32b3d4c8ca4efda58e2142675c85509d6431489f53e390aa21149f1858119d63abc9198e871df94f8e42a878b27c640fc6d78855218648cc42686971fde40bc6ba92ab260a1f0487a906d1e16472281fc8451f7640ba6d7d0c3246636bc7478d749b5f33ac7579233109a36bc81f90c3255640bc6b1885525de21444308037062245ec28a851d207a45cc98c8859219a068c8eb8859034604ac757903f2102053442b90b503c23492861c58110a9473e0b891ce9b5f3abc67592331b5d3f663d186870f853eee42a85811d5e33ac7dd8855218a4bbc27587fb227d3eee4288fbb10aa1fdc9198eaf0b023a1c8a94fbb90aa1e2c422841119d63eec42a85811d5e43bc8b98fd9227e430c28a851d1e3a4334431936d27163a5488d933f22a636bc8079369207e21640d191d71c564c849d791f11f2d3eee42a858124662114955509390d2424c1ce8fbaa5573abc85081711df945a642c933322d1454e42d8ceb1df9467691f919c9a4b34948a9840724664aac4344d9b9b364222710ce2125c94dbe9b79088a05f40bc8444f779c423dda8c8ce21232148fe91f9088a1d7112c84451c1a38242226d9cdb3211142be71090aea6cf4d9c875534f9c424d3a741d3671d064222860d0c12111440671091009f3338847cc4d639ac6422290cd36724313b669b38ed89d033a0484452519c424942964d2c9211149fe93f90889a9f353c84451619c424582858d0b121114d169a29088a46f48dc844526d9c4249b296ad2d521114bbe9779088a5c738849715225a44a4222930d2612111490e7109242a173388485c50c9a19242227f8ce211fe13c7678e90889fc33f848444fcf9f9e42227aacf5521113f667ec90889f4738847d14f899f1242228c3ce21230d3d467a89088a2df38848b750ff88964222792cf2521113e7e36390889ecf1af484450478d9642226efc6c321113f2e3669088a50b11148445257888642229c5c4ad21114db623d9088a12b238484452a38b4e422290bc8eb21113ebe2649088a46713348444e95894e42229e8c8e3211143d62359088a18b11d48444fe991ce42227a6c5c121114e4e24d9088a667125c84450179c42405a8a5ce21229545267109148a28f38848a35381a1123cb49c0527d80660c3c74c8f82a58f422471085c125c53a669188e98a04340848445319a1123a142259318a3af475c42c52e79c424b9a74bce9710c14b9e32592e6a233160442a5021906e3f829b3ce21142942267108852a18f13ac8639088a29f06b46924e219c42453c9b3885b107a4082710c78b10a9453e9b38e8710b5415e3cc90569b5f36bc2fb4ea990b606bc20391509ddb3bb48748aac9b373e5c41786cd1b353e2e42c85310bae) (ReplayFast.packedGroup 6 0x216c0eb81cb10aa0f241ed839f079e0e9c7ad8f2d21ea4db48bd927d1c5a4e5c3df909f261538b67dd8fa7257e45c442c93e310b6075c0e5885507920f6c1bd839f079e3d6c82e87bb108e20cc71691732126215c09a901ca72f4e5c9d286fc99d721547a68cea9f773eec92192c910663e9c796885526da431487a88511ab23cec34b86ff10c200d474c4fbba4864afc96488331f76216c7d38f2d208e3d9c4318855218a3e2487a88510d0e4e5c738933925923e9c796902110c200d474c524390aa490c96488331f4e3cb47a6925110c6343c7e592c7249a446c4284d0fa57e3e9c7968f4d24a2218c19a92c910663eec42d84131a1e1ff4974857710ae3e0c0b88f8f1fc23e4c9b191409a1f3e9c79692bf259220cc7dd885b1f061bea921c7b70f7e4afc7dd92e910b54b267e592c8a3c315dc8f052c99f4e3cb442a92c710a200cc74c92c90f761efc37d52c99f4e3cb442a92c710a200cc4348e99257e3eec42d8f4d2592216492186fb0e061ed4687936b21323ad489f4e99a57e3eec42d830f1d3205c46dc524390aa3d3495f8fa71e5a1edc921936b213f395c84f52c9a57e21a47dd885b02e23bda95fc83d25da21527d3c85527c6216c7d392bf0f761ee4964857710ae4b5c42c8f2f257221a2797d2bf27c6215442d8fa70aee215c0d9817122a94afe41e885527c6216c7d392bf10b24bb48b88f2f22993e9e7d3841325d94afe95f90b0a31346242c59056a57f215495f90c8a1634f8c42d8855107a4bb495f92e90f6e1e4442d92e91eb621547a6830f02e20eb48aa90ef216241ec42b853b1faa0614430803b1f914ba642a8f4d21de44fa95fc83d10aa0ea495f869f07560a7443092e910ae4f8c42d90ef0f1638b2974c85527c6216c9b690f525d205c47eace5710b645547ea9216a57f21541d483ab25d21a7c9f1885b1e9a05c48aa829d10c23f54877913f216241ec3da879110ae14ec72b9217836621a47f09217257d471e430830d075943be0b890eea5931eec3dc92c8a2e3068c9f1885aa3c34dac7164dcf83664dac84f4dd590aa1e2c9b5d3e310b621549b58857107a431a9b5d36b10aa13ac428803327c6216c6908dd510c21a5c0b88dcf23c2052a6ead3e310b634848e7536ba7c6216c690936b239e21829b5d3e310b605c442a84eb10a200cc9f184ed1a423bdc0a5906d061e4dac42a85311baa45c48e38f89120a1f148ee93450fc64e1295ccfcb1d0e4ae287fd0ff25cd415e4348e3d1e76415a8dfd0f51f124c2c8df526da6d6495c93650c78366101c69084e709d613b442880331b9e473c0b890c710c2052c72e91fd1c823ebc791879725fd3ebe34b8e1c9caf395c7d74dd79bae376c7b391069caf395c6ef8dd910c21a5c42a938125da48cc7968f5510c642f46fc8f6710d239c4326916f10a205c499e91b69bbf21549c092ed080e42f44344dd982e221549c092ed2466395c79693331e9a3d544318dd71bb2376c6ef8f431ece4d3c7d1911922de3a3c7428851263200d408a810903e644c47a7812b21760cbc7448eb7223e025c1ef9317201a33d46cb8e4a9d1321549768f5510c60cbc7b3869f277e3a248ca533d80663d3a6efc85527024bb40d98869217b42f472b52d783464b5a9c0d23327023a1c6ef4e57a4664ccc42a8e571ece44648b78851267a21849198faf228e4f8c8248869080e06cc0b89154a28f3a1c6ef5049a702216c72b885524664ccc7b3911922de214401990490d3e3d346eb8ddb0fbe3cec3828415228e39c47728dbd1efa06cc93b90b702e240ec72c8f4f1d1945be862916ea17b375c6ed8f3b1ece3ebc9c09233266621547a68f5510c6376479690bd26964d3c7f887011e4a3a144308e8f10a21a7c15d820123c600d498d9365255136f60b89154a23f3d544318e57015e447c15d8dbca7033ebc919933310aa3d347aa88631bae37646ed8fa71ece20cc423890510d206cc19a8d0f27024d046bb934f1f463fc47478d4f1d0a21449ee90329f3343147cc4fafa7c6216a919d23327c6216a919c85910aa3d340d6923327c6068c7d78851218a495c6fe8f2d25053ebe42a8f4d1f5e431492b8dfd10b2454c9194faf90b248cc8a98859035a48cc0d18faf1ece00cc9f18f5510c6395c6eb8ddb22921a7c34b89052092218408a81f31d5221a479d86ff1ce23f8c7c08d85247e0edc89b8e8f0102404c04f90951ac2479442c81ad02f243046918194a26f21641db8f5510c607cc42a8e571bae3764057911f0576478c89b8e3f07820f1c0bc9151209a3fdc6768d371d0a42148a58d2b233948fe42c81ad2466068c8a486970d3e3d54431886103e600cc4828f671bae376c75488691e761bfc7388fe31f02361472b8faf2092042442a8f4d247e02bc88f80970576478c7379393217a3a1498c8d1f1b2139be42c8e6f233638fc0ab8d92a47f21640d692330346452434b88611ece375c42a8f4d1bb23a3c84a923f1ff605f473d8d21239d3aa67aa886310b206b491981a322921a5c43081f31cae3ebc019869f2092042408a89051ece4f8c42a8f4d1bae37641d98ea9229e3a3c8098dfd212a3a1491f8e031ff6466c37f817d1a5639c473d8f811a420834104933b2309453e42c923303464f8c75483b3021221840d68faf1ece21547a68f5510c6395c6eb8ddb015e447c04b82bb23c6))) (q (q (ReplayFast.packedGroup 5 0x464c9a28d2724ee403c84b4d73882a4ed46b99277232543ae97691c110aa3754862885121ea4f8c42d84151f764afc0b8908721d60de41ba8863277e412c74b50c79bd621546ea90c510a243d46a793e310b605c497684151f764afc7c4930b218e215c3d18fd90f8e41b470a8f2d1f6e052c0958d99243e45d2863c8551bd64f8c42d817125da3bdc42c92a3218e1e2c8b94deb90aa375487a93e310b605c49768ef710b210547dd92bf0a9a14c442b8e571f124c2c6f587c720da3cb48e44dd590aa4f8c42d817125da3bdc42c92a31baa41149f1885b25da21540b88ef710b24a8c6ea8e7b1f7623e47e58e87107a360499f4dd5a7c6216c97688551baa20f48634dd5a7c6216c0b892ed1dee216442a88570aee3752976c855107a4bb291cc30706660db2796d3e310b605c43c18f0a9f774f8c42d8fbb1e5a05c491c885527c6216c7dd840d1e5a05c48aa81b310ae15dc9f18fbb10aa47d48b8885910b61034796817122aa1e2c6e751f590aa20f49764e7390aa4f8c42d81711ce647d442b8861007635ea7ddc8551e5a4f8c42d817110d23eec20a8f270f1621a442c93e32572216a6b5cf4d1cf635ac29d853123fa390442b87971cae3cf470e4fbb905a4bb295cc82f25714afe95f8fbb22e221649f1885b10aa43bc29d8fa703ae3cb482e904f24a2218c7ad8413066a3f144308697107a0c3c99c9225212221a2877d04f1f764f8c42d885520ba43bc73d4f5b861e413c41e8fbb257e4f8c42d8855082645c442c8fa71eb6075c82e8f2d22f639ec298853b10ae395c985909110d23f849188cef075a214479192e31f3238847cf877d2311424695f8fbb22e221649f1885b10aa41748278fa703ae45ec73d853110ae104c7ad81cb070e42448894cefa46233ba827c855209e4974434878b23c133be6779290a4bb3eec95f885522e2216482e925d1cae4ccc3ef8f8b10ad497682783a31f764afc9f1885b10aa4314428936d21ea20f42098fa703ae45c442c8f2d261649747f088631b36446a8f0cfbb257e21548b88859070e478442b504fa57e4f8c42d84131eb6413c34f8697238d413e7dd92bf27c6216c41e84131f4e3d6c0eb8f2d061e0eb414e88611f96413a7add2bf1f7621541bd839f079e0e9c7ad917110b241747d38f2d27c6216c0e581d7272e214492b8ceb279a4b8c91b90c509d63e6480b87bb203a3e7c42b858f0b12164c820851724c223c49a353979f763e9c95f917110b24f8c42d81d7039621541e483db073e0f3c1d38f5b20ba3cb40199397029634849a98e7b1c5a1efc29d927d1fc21bec37e8f071f3e3d4a9cbcfbb1f4e4afc8b8885927c6) (ReplayFast.packedGroup 4 0x10547dd817122022184188803b1e1644d48c89348a2034afc7ca8869106621547a693e310b64bb420a8fbb02e21a5c8808dd710c60cd47e5923906da41bc83691bf1c3a1e6c3cc879710ae3e4c42c926d10a200cc7a79033264e397436791611e3635ac300911c9f973e544348fbb0d2e3f2c7e64db390661bf43cd8813103a215c7c98db29f2b4f8c42d92ed082a2c2442a8fbb257e32b40b88b73151e3e5477b8859167e4b5495191ab1db239d46ea90c52542353c9b690f510a2278c6e98c531d1e15dc2a788571642395c90692d11e9e3e249858a8124222a5c90c8abb15663bb490790e921da3a0c9b38b1924263b847d08f5d215a4f4c87090e71aaa42a473092bb1cc62f745ec8ef5107a412c64891cf26fe21845db937d2202443443191b1236e39ac912909b1dce41e2825d2bf27c6216c42a92ed1baa05c477b90f5107a43144288859254610547dd90ff2096218c430833504be0c4484383789d1f20f474751cf90aa3754862885127c6216c0b892ed1dee216420a8311239e421c9a383751e8e4ed46ee91c110c6396c739936e9d1f21546ea90c510a24db46a78e8f27c6216c0b892ed1dee216495184151f764afc6f590c71cae3e8c7b388571d0a43ac836831105fa0c1c430869725ea3a6c3e087c30f1e3c8c6b98f9d1d5a)) (q (ReplayFast.packedGroup 2 0x1e146868eaf1c3a46fc3cd87991cf6215c71e8f931f3e21648c3858f0a39343634f86f31a1a3bf27f0c8331fc24c2c3488f67259943d642a90f51cf614d429d88571f2621626d9c8330d2e1cec3268db29ce320cc20a81711ce2097c43086970e7636ce6d98e1ca2033e54434883310aa3d349f1885b25da) (ReplayFast.packedGroup 1 0x21547a68f9510d24f8c42d92ed082a3eec95f81711066440487f88631ce236cc430831122f643d47f08f2d26be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000200000000000021000000000000020001000000000110120002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000200000000000021000000000000020001000000000110120002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000200000000000021000000000000020001000000000110120002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 44, 52, 56, 96, 113, 168, 173, 225, 249, 253] 0x2200000200000000000021000000000000020001000000000110120002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

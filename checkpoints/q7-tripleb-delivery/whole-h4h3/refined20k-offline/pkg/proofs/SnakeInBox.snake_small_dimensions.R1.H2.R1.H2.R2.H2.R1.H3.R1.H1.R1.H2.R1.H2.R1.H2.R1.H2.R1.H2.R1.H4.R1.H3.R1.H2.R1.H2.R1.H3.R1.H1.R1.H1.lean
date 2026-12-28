import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1696cb29a)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43584d) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235462855)) (.fork (leaf 0x1ea1d439855) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1822f45689d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x10716f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1111a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d234464889)) (.fork (leaf 0xea19422825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x104a07) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1726dd2a0)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x79072)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x118a2f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x18624c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf616c1d81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14f86e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422744c821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca35462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e2744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112a23)) (.fork (leaf 0x1131a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14227c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043e841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16b6cf29c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c2a819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc39837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1da2b45288d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x154878)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1518f2)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c456891) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19224444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x16fed829e)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2b44680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1111c5)) (.fork (leaf 0xe619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10813d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63746d89b)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x179eec2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x167ec829a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 57 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 52 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14e86c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2444688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023c460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17def42a6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10a16f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63b4758ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1736df2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x105163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x2023045e8a1)) (.fork (leaf 0x10815d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16eed629e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x120890))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x20220438861) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 54 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x152874)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da39452865)) (.fork (leaf 0x13225c4a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21d439865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623445883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16c6d129c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844e899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1da2f45688d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x180efa2a8)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ce2dc53827) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4b88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x176ee62a2)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219431825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3184b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x150870)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x11218d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021e43a869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15687c)) (leaf 0x1121bf)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a432849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2d452825) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0xd219422825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1696cb594)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22844c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17d6f32a6)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1171a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x172ede2a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629c51883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a432849) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18628c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14f8ee)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xe61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15587a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15229c52889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120810))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17e2844f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043c871) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1776e75cc)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a232463889)) (.fork (leaf 0xca18c22825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x17a2844e895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16bed029c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c48821) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea35462855)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1548f8)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x16626c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f63bc758ab)) (.fork (leaf 0x14227c4d88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 53 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1766e55c8)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xced96242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 56 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1706d929e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1181c5)) (.fork (leaf 0xe619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c51863)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a452889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63746d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x202384688a1)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0xea1a432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1422644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622b45588d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14e8ec)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c147) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32462845)) (.fork (leaf 0x1021842f851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba35462855)) (.fork (leaf 0xf21dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e6f52a6)) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x10c16f) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca19422825) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x173ee02a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b61742d853) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10c15d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f636c6989b)) (.fork (leaf 0x15224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xda19416825)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16f6d729e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10213d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x184f02602)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x20220438841) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 60 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3983b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1161ab) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x107145) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x19623445883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2cc53897) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16ced229c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1da2b44682d) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1816fb2a8)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1111f7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2844f897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043e871) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x176ee65ca)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda19431845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b3)) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1508f0)) (leaf 0x1822e45a839)) (.fork (leaf 0xf21642a849) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11518d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x72064)) (.fork (leaf 0x1822c4568a9) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1141bf)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4d897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be36c6989b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b435865) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84e1098b92881f20f44228bac87ff248462b892487f32e846338b1e87d724c4495825e87c32e642d8824d039609da1e9c9b307a50e9e1d283a704950f4e4db825e87830c8c12543bf828e052412a43bd966a2c942b743bb8b22159a1dcc94f12a6094a1dbc567076b0e841cf824a87672e744c881eb13290e561ca839304950ec6836907c85b30b6474d43af85b23a621d5c2d91d2d0e7616c8e94872f0b64749412d825a36aa1c8c12d1b510e2e0968da686f304b46d24373825a368a157c2af1b390dc61578d9a86cf0abc6cc4365855e365a1adc2af1b290ad615a8d7e86ab0ad46be4351856a35ea1a6c2b51af10d1e15a8d76868b002c6b743438592346219ec2c91a2d0ce61648d14865f0b246894315857633da160c2c119cd0c4e1608ce485870b0c66c42cb8586335a158ccc905960ac465d4311859632da187cb8911290c365c4889286172e2439f4309971a18aa0c7cb8b031d05f65c3817c813f2e1c04f406f971601ba028cb8700a10bc61788b9e860f22b454b430588fa04e2180c39d04950bbe132865712b21932173c13d171d0b9675688af1d5d0b6674780011d210b566c0873b1b050b4e406880f1022204c12f894912962eb2107c20f172506365c5818b031900ae5c78139005604fa018cb9b069e00c41ab42d197221e646148796858b2c0455042bf99de33c415ec66117290ad66b9826f1ae90abe6c88d9303172e4c0c5874d172d0ab66c08be91b050a9e6d68daf053707145c9412d9b3e09d46d040f98d3203e45cc410d9abe35745f18d328017002c6ac8d4880170b4408682c91a360b1c68682c519fa0b04676812d054e0ab415782b50536002c83d907918f9002e0058c8a85370a6c64c42b5857a328a157c2b519610ab61578cc0854f0a9c668412d857e337a086c2c9058e0aec16082c31a5e34c468e8d1f1a3234246858cff19f2339c66c812d05620ab465c8cbb196a32a40868ca6825b3324661812d171d0b4616482c70576350c6a28d33059e34ac68c8d0b19ee33bc5e78cf0859f34cc68e8bdb1a3d0b2e1658ca504c2329a165c2ad19510b2668782711a210b1e15d82c519f50aee16382c905760ac41568ccb199a331465c8cbb196a32a40858ca685930b0c66d42c7858233a2162c2c505860afc66e42c5858233aa161ccd300063352160cce104ca338a15fc2a70576333a153c2af054e32fa157c2b5055e32ba15ac2bd056a328215ec2bd057e41e483b8c7a857f002c64442bd8536325a15dc2a7056232f2153c2af054e32b2157c2b5055e327a15ac2b5057641dc83a8c788577002c64342b585363252158c2a7055a32aa153c2af054e3272157c2af056241d48398c768563002c64242af8536324a156c2a719360ab4157907120de31ca157c00b19010ab614d8c8e854f0a9c156907320e231d2156c00b19050a9e648829b97163232005cb8718fd00260048c2700150a5e0048c2500150a4e0048c2300150a460048c2100150a0e0048c190015001e0048bff001500160028bbd000d09d60028bbb000d09c60028bb9000d000e0028bb7000d00060008bb5000509be0008bb3000509960008bb1000509860008baf0005097e5c68b89175109565c58b87174d094e5c48b8d1749092e5c38b8b1745090e5ac800a84172c4400542099476002a103ca3700150806460800683fb22fc00341ed917a001a0f5c8bb000d079645c800683bb22dc00341db916a001a0ecc86f0005073e4358002839321a400141a78eca001a0d2c763000d068e3b0800683431d7c003419f8eba001a0cec75b000d066e3ac800683331d5400341978ea6001a0c8c7250005061e391800283031c7c001417f8e3a000a0bdc683000d05be340800682db19fc003416b8cf6001a0b4c677000d059e325800282c3192400141378c82001a09ac63f000d04ce31e8006826318ec003412f8c6e001a095c635000d049e3198006824b18c400341218c5e001a08fc5fd000504762fd8002822717e4001410f8bee000a086c5f30005042e2f880028213001c2f78004820f001c2f68004820b001c2f580048207001c2f480048203001c2f3800481ff001c2f2800481f7000c2f1800081e3000c2ef800081db000c2ee800081d3000c2ed800081c7000c2ec800081c300242eb800a81af00242ea800a81ab00242e9800a81a700242e8800a81a3172c00440cf8b920022066c5c50011032e2ce80088193166c00440c78a9e0022062c54d0011030e2a580088183152400440bf891e002205cc48d001102d624580088167121c00440af890a0022056c313000902ae188800481530c3c0024099861a001204ac30b0009024e1848004811f0b2c004408d85920022045c2c7001102261628008810f0b040044085834e0012041c1a5000902060d0800480ff067c002407d833a001203dc199000901e606b800480ef0354002407581a60012038c0d10009018e067800480c30334002404d81920012025c0c700090116041800480630204002402f80fa0012016c07b000900ae03c8004805301dc002402780560002012c0290001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8461088b9283ef07dc5c841f183e22e420f9c1f3172107d60fa8b9084b309645cb425b84b62e5a003c0070599097612e8b9686af0d5c5cd45a38f2e2e422d0c7911721167e3c98b908b3b23ec5cd459b91fe2e6a2b4cb1f17410d463ef8b94827704ec5c7413982722e3a19cc569174109f613e8b9884ff09fc5cc428185022e62199c2650c99002600485cc85870d441998d67021a35a45c78d491a9a34dc1618d1d01f2347a199c3391a9107be0f78b90865b0cb4199824a892f125c125413f827e2e3a2a9c553198d0ce619c8d508b33058481e459382c240ea15fc2bf19e5151e2a38d0284af2e5c05d82b304ad163e5ca865d0b01162e47e8b9a8b032e5440887e28aff4044581901286ef3c041bb8f028ae738dc40a8e388adb2e5440787330fcd15967a989b91ea9158e01582548abf001412a455b9cea0ae473945599c8a391c71b8e391c562ff471145559e0224cc781451790022e5a1a9c35317350d165cd835717820d4a036c06d171d0cf61f5851704bd085e10b8b92862b2e7c176857d099506be29981af09f90b3e30588fa85931dac3b8825285732e3c15c8b92858f2e6414482788577093c126824a856b2e7c249850709950abe13085fe855b2e5c3a4880f1009050e4ac895504a504b65c782e717a2050a094c40708062eaa005c2ad0aaa04b415782c11b1e0ad419e831500160aec16382c91ade35c416781291a3e357c3548cf0825333dc68583451a3a357467f8129171d0d1668c8d071a2e34b469f8d491aa90c5618a8d27068a043469d433d868a043419e8d3f1aae002c6b84555854e36e2156cdcd1b9615546dd82ad1b7915561608d8b06e20e441aac2a71b6d0b061aa85550672355c160833d1a8115566b683391aa2352219cc2c11a7a34ec16782c38562348a160c2b1062a34a2158c3390aaa156416082c30aa60ac22acc2bf19e915562a38d048aa72e3c661806d1989154674080071d05153e75d80051d79153676488e91d95152e5c78f8f09023e32275cb9f200a122c8034161973e058481b84eb206905860b08ba08a93417414b905e868741940049066867b0c5469683430a8e0b1c6844315867a152415f83148a93151c68342a79b5a0a9c5cc87731b5d095e12b8b968a8f33fc05e8d008a8335746af87170a7f1c4412f453b9df63c3c7888f011e063bd46078eec8a6f2e6c3098a0308cd14be12f852384e2095228fc2ff065a0b5a28bc883120514462758b170ae11436408880f07d5142e000832105c20b5a281c7e51729140655d8aa089b73f8c26d8fe487030e044998b9a89f71f745ca44f787060df412a44ed9ea63d5420589cf17390c061cc830089d715fc5cf43f78ada2e8204ac3f7012a0ff2274cb910372143c0f8429b8f2a2e42056c29b0ede2e62018cb9b06ae00c45cf84d3099602b404182548943236c470825280db01b45c940e581ca039c125449f8942127c12544c793222e72262c57d092615ca261c70f175913064e589d104bd12e661e89f08917147c5768b9a861f2e6c5ce83b313220bc4187448797320aa40d58280890b15742ac827688d30e24245442f9436289c5d644258e321c6c5d641eb8f521e945d641d9919e094a0e7d03f0b2a41020b0d035206e11a45938b9c82832fac10a4035955e2ad45d64027890a2e6a012c027004a00bc2178035006d00ee5298a5104a500e66f48dfe806f05045c74035804e00d401b8039085e00bc01d802504c207645cd8b9115d610dc0ce8b9314062e6c5c784b908ee12045cc87691192109434b89f102c2073c12941d997262e6c5018b9115d612e45cc883b03d5073e5cd81cf03b223ea0f5c8c9084a1a5c243416d82da07ac35d427984f22e6225fc4e1175512f654d8c57153d068e0d18b9089732e3c1548142896f2e5c5c881970346202225ad01d0522407a259cbf704f112c65cc82a3088912be2498570895b23244f8440b9ea6102c7aa44ab9fc63f9455d8abd04bd12a60a18b8e894f0e242b640bd817a2e3a251cf251e75123e7cd82831f391226822848e827b2e3c154813c885f009c01a8039091200dc5c9802f0076009400184a3085e2e6425382a9171d129e0138489004a00bc173442f97362e445758a03119623f4495883b085e097c0b586970d7d1296249856889472e6c5c882e7171e0aa42128b98834b06940cb8a9c893b0664828448f8332413a1e4c3c9173912362be8570885f2e4441d842e85e70bcc5cf442f8eda06765c88795033a1e4a0d2c1a5172105b60b6842e8347068c0cf8790885f10bc12f4197832e2e42245c57d0ad506960d281a10f2112265e88b8e885f2e6c21781fd11f1121e35f88fd02d60faa0cac54303290f261e38c05079110be0b6842e890b097c1f588c710ea23fa237cb930a66084a235cc7115b511a681a8585206d119e5cd88fb18b623e2149c9bf1759066682482932095065e0cb81990f21116e34986bc888b2e641228276843308645c9443790862e520b7c16f033e097a21ac92d125e2eb2219c17b04bd07ae5cd817b07d6097c0f588f88863133c60284d0885f07ac12f44259076109213dc27b173109de13b8b98885b0a4c2d0442790f623ea212ca030d2e1af2211c31f0632092a1e0c32907811086137872f0ed61ca2128c26f048a09445cb874b0e510a061408bfb04f5105e204840504a9)) (q (ReplayFast.packedGroup 6 0x1a0e50886130d03197c42186bc8cff2e64143829d050119f65c780f7055204fa2c2cb350b0a2e7233dc13502621afa33cc941127a2eb233bcb070a66247212dcb9b0a1e01241a7425984b22fac12d46758e9217620fbcb9103e22f9c0fb4405973a0bac20283ca8ce7182415741b5836a092a181c2d70a3e0c0c48e46718c160aba336cb070a660cf612f83eb1146249a120c33d173508ae43d8570844b0894115841682e309040b84141972605041094497892a125a334c2df05ad199e0bb81f48ccb0b8c16b4601831212422ffc21b043e09522fec0f708ee10e22c2c585173d0cde5c88047043e07ca0e3c03f038e134a19ac335066e092a2fdc5fb13fe115c5ce45fb940a2e6a178c2f1111a2e6a2fccf611ec6102c7a38f291e6517de7df8fd2873b3ebc7c1839c8beb3d647b645f39e5e3d222f8cf2f1e8517be7838f1c8bdb0b9477845eb9dba3bc22a8cedd1ded15362a8854c8bd338f472945e79c7a39622f2c3731c4d17067088e268b333844716435b86b637fa153c2a71bb5165e6e08dda8ab70a9c6ea454f9b8237522a5c54b1fd218047e8454b8a9618047ea454b8a96153c2ff8fb08a97152c7e0454f8a9e0e742fe8f848a9f15242fd8f6e8a93150c2fc8f5a8a870e5c2fb8f44872f0e5c2fa8f30872f0d942f98f1e86cb0c4c2ad8f0886270b942a78ef285cb0b941898365072e3a92172c2e51dbd0c4e2a183130be239aa2a1c52f0bde3952297c3830bda38fa1c1c3730bd638a21b9c3730bd2384a1b9c35b0bce38021adc34706e637aa1a3c2a706b6375a153c347054e370a019c00f001a0984033842300650df61c1893912860df4297448390c21d0a1c8cb75112d029e24180a680e7120c03940578906015a17bc54305ed060e2a1818280ab150c02a40a38b2e028a0c9c5c1032505962e0816485630ac41c842cb8562353416585e51ac90d1e15883470a92353a2a9c5530b3118762a9861c8c33186430e46619fc23fd232dcfdf1fe9193e7f08ff28c9b3f7c7f9464b9f6e3f32324cfb71f95191e7bc83ae8c8b3d447b346439e9e3d9a320cf511ec918fe7a78f648c7b3c9479e463b9e4e3cea31ccefd1e2518de77f8f128c6b3bfc78a463387163ba216cce5f05b118c673082d88c5f38d4724462b9c663922314ce351c95189e7038e1c8c4b382470f400b801637da30fc00b1be90e466a6834685630e441588d248723348469c4371a0a6187a1aad05320b10b061608dde86230b046ee400b8582002c6f042c386223712160c62506aa0e441b882c305823632312c3111b9118861888dc68c3f41541a1449da08e12722ccd0330b31187681885988b2740bc2c9461ba05a164a2a9d0030aa5186680085528a8f3ffc2a346059ffa151a240cffb090118067de854b8bfe3eb21d7cf8b075d0eae7c483aa891f3e1c247854b1f29123e2478fa28bff17f42ff8f810a963e422ffc48f1f3d17f67b585fb9eae17e67a085f79e5a17d678d85f39e0a156e777854f85ca3b6a1c5ceab07150de6754837886cf3a9c1b3454d9d460d92172c3970a9a153c75082e51d61153e2a78ebe8a9b153476642d99ce20b621a6ce6f06990cbe736832e8aa339a418943978be20e5c2a88e670ab639da2a8c5511d0917c672885ef9c7617b671285eb9c1e17a66fe85e79bce0dce6e9835b854e36fa1a3cd6305950a9e2f282a706e60d6c6c28d61068d0a9e1538db08bcb352c2a4cd211a690afe65a82be876332cc15f434387620d0c2a4906286870d0c83543b1876217942a490608bcb0d0c83445538aa6406c275900e8aa712d481345478a8e4064275900c8a8f12d481244818902405c275900a890312d481143af875e152c7cc43af891e3e9a1d5c3ab0a963e5a1d5c48f1f490e761ce854b1f250e762478fa087170e2c1ce82e51d710e762a78ec68717153476a437986f20e2c1728eb68717153c76243798a9a3b4a1b3c36706f20b9475a43798a9e3b0a1b3c54d1da10d961b2836705ca3aca1b3c54f1d810d962a68ece85b30b641b2855b1cfd0d962a88e8c869b0ebc1a6855b1cf90d362a88e8a865f0eac197855b1cf50cbe2a88e8886270e74189855b1cf10c4e2a88e8686230c441c582c31b120d9a188c2a71b690b2e165837906ca0d346c342cb854e36ca15fc32f0a8e0afc18982cb0622154a1dbc481171d06fe5d08591076d05c613781bf031205c2280c8a30a0115c600088d9115221ca28fc0010a3d12be5d0857d095d11a65d083890afa11a45fd85708bc711a45d045e195c22bec56d42c586060b121d1cba107460eea1fdc40117a20fea2efc6bf18661b122eecb950fce30d43f2456b974215c45fd856a886310c45cf40d984e203622b7c56f1741159e2b38ba08bb715c45d045d990122e5a2ebc805172d17563f18b948ba71f845ca45d18fce2e522e7c807172d17364018b968b971e6c5c843c387862e722e4c00110e5171e1488b148b8b00144624297852e171a2e1c2710d0d16fe4cb8b9c8b5f264c5ce418f8316063a16bc00105ad16b64ca8b9c8b57000c32145a992062e6a2d3c9011735132e2658b9e892309bc0b843c5878a2e721e3c3c717390f2e1e58b9c85070a0c248409184ca02421a7c34f1735134e1308032842b08545c94317800a0c5a268c4d3173d13262648b9e899f133c5cf44cd899a2e7a166c4d1173d) (q (ReplayFast.packedGroup 6 0x35740aa8b8e87033c041c08f028f33049c12f47979e063c041bf87958aaa2e6a3c9cf01181e3c0a2fac5f507391e464ad838917391e3e5d5852d0442084a0ecc8d503b11e36035813a8f0f2e8419c8c150add16de2db8b73173116162c28b948d1f1ecc337868e8f0b1a6c68f810d1a910c1e58083068ed71a4c32987b30ed51e0e0d981b704951df65b98b988ef7312c27d47799722184c427859e8eef2e5c71085731c563902394cb910c261ca23bac6050d530bcc35447739fde1812382c70517391dbe5ca88430ad91db64b0896504a51dae4b2866f0665156672385591c4238aa3b4c3890b2213123b3c27f17b209da3b2c2ff070e19921acc0f309a50b7e16f8358812303bc04844bf9fc63f9426d84be8ec738dc39e8e388e772e4414481f0847b08ec11e8baa82f305e439d8b90812302dc04840db81b60374125475189c6095455d87508ec33fbc7ba8fdb07561d7e1798fc68ebb17ec35e475b98020f1a3acc13917ae04ea1fdc8af07f51d5e5ce83cb179a0f123aac73304bd1d4e001841504a91d46001825e8e9f22ac2e44029805204b22ecc2b90bb10b9e5c8817903e50136173804d027105e60bc8b9e8e3f3bb47858f0d0aaa3b642f542478e3e091c5cb4529816204fa1ddc4ff0a5108fe5d08245077508e66f18de5047208fc12a46ad829605345d544a5974215f425246ab84ea097a34ec60f0d5a1aac34e825e8de715fc37946f58afe1c841d88f111e463c2c37a42c385aa37445c98b911b7a1a641618dd91bd91abe2bf872107621aba351c57f0d45191e3908646873b0ec4390839c891f1c84247462185aa18822a6c6d10a990b9616a86d1057e0b9477b43678da20d9a297c2d5057e14bc72c43798da20de2319c6d10c650c4616a83108e9b0b5416142a7857e0b5415342c185aa0b021cbc2bf0da20b541cb8f4286270b5436882bf062517b615f82d50da217b22f2c2d5057e17921c1c2d5057e0e0a2a1c2bf0da20b542a14365857e0b5436883651e39156e15f82d50ab51d1e15f82d50a5e394a1adc2d5057e0d6a1a3c2d5057e0d1a086c2d5057e04321b9c2d5057e0dcc71646278016189a312c00b0c4918662bf86188aa715fc2a9461d8afe18722a3c57f0a8d18162bf86048c970ec43254649876219221d5c72107550ebe3908f7b075d1d161d88fb285e70ec47da42f185e20bcc5ce4743837a0704125474183960734125473f8ab2382c70a473d904e208c12f46d991521b622d7c5af18a216b239cc21117e6086239bcb9d070a105c1e4437d9e020df4781470593fa1c1239ac321064e092a373cb9d1e56102c37347319732070c151827e8e572e4430387299086167a393c2bf05aa37441ad4725809214740fc472386ee3bd476b8ee08b9b378c34c87a71721145e2e68c4b0a2d1c7e3db8b948b6b16d42de8ba116ce2e6230fc8cb15b5002e16a861f0e46373c369871f00151c8e188800a8da71a646dd43b19f5229547d542d5973e36046c183b105aa2e521d8c17917210afe36982bf0c2a0ec2369cb910da60afc30b83b08da72e6c1d8804f057d1b463688b9d0da51c867bf84571ef91c7e16182c08d0f1a1c5ce46d59732037c15486d487f32e845a08a4f07f100f60db803c80bb017401284d28ccf086c33346a19732037c35041dd83ba2a7a38ec065171d1086129803b0e961082385c119022a0f0a348c691172d00f601e84d28ad32e845a185688e1330c435f4707973a0bc4382c65f098d016e012805b09a51c0e2458b9e8e032bec1058aa08dff20fc42484348dfb2e443098aeb0592067237dc58b03ca167237cc6170c26134c0db8b908b572e64425884304f606ac5c8419f86a2067c2ea44578b56285c22b8b9a8b5728545ce41358082134a098c13502621aea0f5c1eb0b5507760ee8a968def0aa45c746f59e421abe79c8f4b0d5d1ac65cc82a30d611bce7ee86610d461bc67f88fcf1fad1bbe43b85c88ddb3f5c7f542319bc608c46f246eb840607da374cb951022197415845838b060a5a373cf3305973d1c7ae42b1972a174c61f85d4821b0ac408682ca8dcb3b8477a46e39bc61e8c6f246999bc6088c6f2441b9ea6106c7aa4043972209542ff804303ed04ce099829a826f184409b86988dc33f0c7eb42f5973a0bc45c382f48dbf0d541b846dd9c1a385236dc9310d3113067a984c11ea91b6643d85c886630cc4195824a853f0a7c13d46d78e5e094a36acb99051206ac13d46d39d3a0bcc74f46d19d3a0bc474f46cf95be171a366c28d050e2eaa2b4cc710ad11abe32285f90c8e3dd432483ab0d5d1ae640686b88ceb2e5c40786748a07068428146c98d922e3a365c25f07a622844d746c9855204e235cc81317591ade7a58f608d6b2e6415486b1838609da056cb910d622e440568b988d670a9422246b1987e0a6a357c64d1f6a1a8c354cfc70d4f3f6c7f746a5915a2c0449346a38c32181424e861b06aa12241b846a197320a24243469f9022097a34ec8110b85168e1558baa8b430cc419582ba851f385471540ad8b42168c14780ad05011a665cd861115d6166e2c58c510b35195e32b83328d23204433585ce8cf72e6c307858b0cf604d461886c28d1f194c199468d973209dc5f7827c8d1718442c58137826e0a6a344c59d026216a2343c3d304be220c2df46858a1206ba294c52909f9) (ReplayFast.packedGroup 6 0x21dc70148b1871a3c8a450ca110c2e1af244ec03b0e962a5a44cc60f0c12097c01d81dc912f2e842ba85870bb50ea61d484a4912b04c41e9825f03ca16fa449c8ad1541016602c84d291232e842ed8bf9067120ce41989228c5f0ecc317488f8e2e1aea34fc80f0d3d22360208032902f115c1a7449182ea124207ac04101ea00ca2eac5d50bba161440b488b808215ea444c17906a1032e26580cb099d221e5cf8ba10aea176c06484d086cb21dc1c6881b062617bc43e8364910b179c19748819722012443fcb9102ea14740f74835878220d223dc47b001121f63c98eec839f073c81f8b4b2081073e0e78b968c4b21dc70286248ab338c42ac42278c5e140a112c225044e04a2281c6c118561b120d3c1a70a05099e40a8267172d05be097816e836306c45c948798c0e1b5a317c35102de1752087c609021e042c5cd862f0a3a0d4a300c1750c0121de6fc82471bf51cfe5cb8e231c5e1cfa43acba1073616441fbcba107ee159a439c75f1fb521c646c88df04a5178e5d085910bc50ad65cf82ed056906d60dd81b490df17ac436c5e90a99219e5cf82ed10cd21ae30a804f172121a65cc82a50f761a32433c57d09a121962f885f490c7228c49143cd882e0e241e642639c6e098c71c476d97320a9407b868c8b93094c3b685c890bb217440dcd1d1a3e03e45c747bf9c2e38ac40d4247848e1efc5cc44a78b22129a430c7451df1217e46888d704a50fde60d83f690bb04346a4485b974216c41238791094a2e745ca87b1028521666308ada90571fac415862890af2a7462c8a9e888f1b0c360879f009e1fac0f7443d887a111a355c41513961aaa339c6950ce521560bc877a89ef3c0427b8f0290a73c3c29d8f011e06207c77089390ec621461978e411cad213e78080458fd23c0a016cb91008e07c4022802d0275213637387a490970d8c1b083528c93154432447f78b021fda423c175099521160368067124501d61e1807507950cbe3ff832e8a9b1ffc2a6434d8ffe0d32318c7ff0c610b663ff82d886271ffc18945ed8ffe17b21b2c7ff06c9210603689228d571aac12a483d971e037c0a7813e90770e1c41cc2fb05ad20d624b850709f920ce2ea83510d7604940b746f3891e1bcc7e18fba90632e6415182768af703d403284d2852f15ec14b46b1973216c4358482f88820e1421c482d80d21be2354c613172118ee7708efb0a7618d4791863b1e6e18fc7a586471ec219343e886a90d4520a65c7806b0d91209e2b28f3e8dbb39142ac85730db920965ca850d0bb917665c7806b025912ce13d84b30bb1208e5cd83eb048218442cd48218e7a2e52358cb990e622f6435847ab9bc61eac6f2481f9e02250c781481b9c86382c2e048199fda3eec2fb444b9fc63f9455e844a902f132c0bcc179172912b64fc84ac9017001412f4809973e0ad4283808381061342256ca230959201e7e186ec900b2e843c38b950b0a15f438248038e2a183c35d47138e1a1c4c2554801972e2cec40985d68fff39943f58e6285830b046e88dd8871b3c6478b838d12b62e72225cfe30ea23f920c8c69305dd059e0b3819104a510fe21c844b087e2eaa25ccc6109711efe3df8b948443088410e8baa8667195419947fd975a204c59585d480572e3c23b802a8ff70aec3e184908ff336f42cb8b911bda37bc34c8dcf0a9d12ce5cc84b304f51ace3598b988fef067c12f472d96962a5a35fcf5d1ebe159479f85f0852726ec149462f855e19cc317464b871a255c5ce4447888e2eaa117c16b0e59089e113822f082d192678583770e3d18be0278b9a8c532e6413c8bdd04fd158e31786291c6e38e47178e2317fa3882245c5b1093e159a180c7c30afa15aa0b5c6bf02d61af204acb8f060211dc04a8562875f122c5cf42f3875e0bca1b3c3af0c910cbe197836686230c446f842c1858237ca179c2f30c95123e1798fc88717123c7ac8f7286f30de4368838b1dd51fd61bc8ee68e8b0de4772448f891e1d121d5cf7707551fce07c8b8e8fdb03e45c747eb90962e523b2c32d0496125c3b2459f8b3e2e52333c66717211b6646386d88b5720e42d5422b92aa08aa0e3c329038d12365278ba114aa12345cf47bd81f61ef23f4c93909ee250c355475189ca1d423f3c495070e0b8c28f47678ece2e622d7c5af17391ce639c8b92807b039c01e46518f66194433183328b37166c5cd430d85e20c3204fc2bd013d027615e8b87013917362e68de48b2f18842cb47e5907e1b0228bc517172d1f8e47388e504a51f863e18b65174100de5c7803717ba04ea3c6cb8f05521e323efcaeb0df51f7628c851317551f660628baa8fab183c2d3469b893e0b5a25cc9f109721a6c13d47d19eea0eaa3e7ca55149e0ce23e6c1c10f9701a426947c982421b0a2b4c56917411ed65cd8aeb0c261672332c665049515a64a88b250f6a15a23e3c6130c2a0d3a396c6fb04bd167e396880f0ba1122e26684d102f2122c2cf47c58f7a094a3e1c4990936092a3bdcb950ef60d423e0c47908711ef607880e90f6210823ddc0ef01e6092a3dccb8f027e2f1c01b46478c8e19223cbced91dc10e063cb838117551ede1a3835b00721a646e744a9971e04fc5e484a88f4f3d743d2c7451ee2123a3d1c155171d1e865c7806b0279096612c8b968f3f1b0461486c28f3b0edc09f479b9abe)))) (q (q (ReplayFast.packedGroup 6 0x21e0438b92822324e412f408789e213bc5b68ba1010e0314037889713fa2e645ca865f048a2e5c5cd84e709e613d4580852b0a6207e4088820905761a4c34a800105ae00ec1298b8f115e063c3a586a1090e0aa454b872d0fd60a2c288859f0fb22eac2c0804f03c211c435d84cf02be14a43a842098a6213c42778b6d174201bc44b8b9909ce13cc1048b6d174201bc4fe8b950cbe2e6c024804f0d7a1fac2438b8e84131f641458487171d07e65cc8285053a09ea088cb9b1732010426987d9041a0a2c14040b3929a288c4f8409d973610f45d58357016610e2047cb99050a0a7a039cb9b0082134c1af835280df2e845b68b99018a0934037839f03f101be5b68ba1173203142798111011e1fcc0378179010e02740398ad3021507e63dd8b8e83bf17d41ce816f88163ca2085c4f309de0b5c45788dd13fa2e845ca865f048a2e5c27384f11602042c5138a1b02de212441f80b50d722044407818f006a082c12f8923024a1f22085c4f309de0b5c45788dd13fa2e845ca865f048a2e5c2788b010606249c56c8b5d16c204ac128814302161af4361883f0412043c2e985851656176c5d68b4b0e01063e4578a9d188a0b120b7cb950baa0d4435e86c1101a20444078b2f12e625bc097825f021e00d42e2410f9022203c35c893704bd01ce27984ef16da2e645d080c50fe601bc0bc807313fa023c04e82d7115e000427884f504e609b446e8111172a197c1228b97010e139c58084b9144e286c56c8b5d15a6094405a880d1022203c35c80af05de094c0b7810f02162504491416f8d7a0abc3e9816f076600d42578b4b058905be361812504bd02d65ca865f0bba174c41f85851656176c21784d116962acc55040af8fe21fbc54b409d849a1eec5c7408f89e613bc27384f1035e2e4a046cfc501a21bc42a3861d0c36127424486de80e72db45cc80f7171d01be0378531172501be3f98ba116da2e640628b951736139c4fe84f509e6044413681f9018e09cc127824d09de2c045c780f30f7601bc5d084ef09ce0e7c0c7406f84f215f42bc855d015e0b5c04782350476023410e825b05f614e412a85450162029c039809d01b20f3c03740af97422db45cc80c5049a09743f98b950cbe2e6c27389fd09ea13cc088844704da07e40638b8f01e61eec6a48ed91c9e09145cb85731c42382c3c28621058222d470c8e2f1c8a396c1a687451ed234cc13986270c560b64319902909de13c45808bab07021f640af8637008e077c6ae8dbd0ff215244598e170b821ddc2f485e70a9a0cbc770853b0aa222c4785863d116e3ce4057839f04b502be77685eb0bde3cd47a68645073e0b5c1a7844d015e02d47948f530be63d843e882f3047202bc6a48699040a374409d816f07e63cfa11ccdcf04d63cfc17d816f0a7208e42a280b10f6d0d3e5cd835701660dfc1bd88dd05ae22bc491806d027602c42ff8b9284f313bc27384ca84d7253451184b884b713bc28f41118222096a12ecb6d173203dc5c7418f974215d426a80c90ad503165b684f1018a2e3c35a8b9282df02fc05a8d5d1ea60d947ae85f10f4a17d42478fc51fba1bc4330861d093a1b7c244861b0a8e03467e78fd7103103163f9808716da2e6427784e709ea13c44fe80d1018a0a1413f829d172503465d080d1019e1d9c13f83f70ade2e543f5895b0b0a15f432f86c10d7a17541d9816f06a103165b68b9909de139c27984f1018a23045b684f509e218a45c740c593fa1fcc5cd8b6d173213bc27384f309e222f406287eb05160a245ca865f0d7a21ac3ec40c589e2139c4fe87f317362db427a827f172a07e41018b928173186c244408796da13bc27384f309ea13c41238725010e091c5b68b9909ea13c405c828504fe0a745c940b98fe627f43928b950cbe05dc0ba8179048e2e845b68b9909de139c27984f104f21fac0f0828b051209ac36086bd069e0d4c09783a9085602e4062846108ca065445f8bab0a62033c0c783f7077a256c3bd84fb07661cf412e427996da091c27a84f10c522e3a043cb990d1a09e406880871183078414588bf0fb30d3c1a980b90fb122fe5d085750ade0324268472589e2091c5b6872513fa2e84278824709de1e1c2bc84e7117a2db45ca865f17362e6427987f3117e1fac14282890d7a21ac1a78353017203145d58531172522fe3f989fd09e2091c2738b6d172a2e6c27a827f03f2080c5c94725971e1ad45c941f98e4a07d40fc86150d0122f65d0857509aa03242b74589974215d42c4856e9177161426548b98cbe1a0c45081ee8f6f01cc037c13b00da01ba31dc38d039e18ea379c1cf0de5152643b881b0f6d0e761c6881b10ee1ffc1ce86d1057e0b542a48f6c8deb0e340e786f48e4f21dc40d87268d5f073c35746a3839e1a8a240c38d10ee206c3ff857f05aa0ec439086d1057e152c24045ef871a17ba172c87710361ffc172452f903621dc297463d871a18f2251c38d09450a9e40d82a6872f0e3440d88770ffe0e5a189c81b10ee0c4a2f6c81b10ee17b22f2c81b10ee17921c1c81b10ee0e0a2a1c38d10ee206c3ff85428ab7206c2ad4747903621dc3a3435b903621dc1ad434790360d1a086c81b021900e643b803886e721dc40d83728c4f21dc313400b90ee002c7038e1e893b073c24e4489839e122245bc38d1e4122d643b8e049167) (q (ReplayFast.packedGroup 6 0xb45c88b95015e25644aa8b930592197c06589fd0842237430382af0d021b1c0368b8f029e037c12040af805a02245d080c51722091c5ca865f0ada139c27785d5102227f458088dd15b22b1c56988230266197c5c888a30dde02bc19984210e5605e43eb8315076504ce099825e84830aa409641338c1a04cc36340cb96da2e62062c02d172203144218b94818b2e4c5ca865f16da2e6404489fd174200b45c884ef09ce13cc27a84f10a621e1c2c2877b02f21ccc0658b9f0afa15e4062824112b2255443c8681171e037c35a42418cbe2e641d985ad02f62e3c12f86b50c1a037c34040c597321b1c06286130c2a1d9c14e87d884731ab40964089972e2db45d08b99048a13c42778b9f0b122e540448b92841b03dc3594089972e2e6412289fd005a2e4427384f309e214c439886b10d061a043e38615019a1f645c780890176164412c402d805a2e7a105c6970d662e3a104c12f0d8108164fe86bc83eb106c12a81ef9ea610547aa41dd9ea63d5420d8753098103160628503173506be5a48306805b2d9401641718b36183c120415384e2097a085c0c3087903162ef886b0a06205c360406f8f3e1b0c30b81ee80b303145cc4025804a0162016cb6d173213bc2738ba1005a01bc126855d076a132c0a9824d0215054e27984f5171e2e4c243871d03c2134a092c5ed0bdd01be5b684f100de08245c9406f824a2e84016895b00de28445b68b9909de13d42788b950cbe1e1c1cf8389100a16141d9887b02a61fac3148b8e82a72e543f98b8f01be1eec14f86bd04de183c12987b30fed04965d08b6d09ea13c45cb812516da2e5c277802d17422e64085817502e22e4a092c4b11725042e1cf87bb171d00b60168b92810f3d4c2088f54805b13c42778897005a2e845b68b9904722e5432f824700de082c5cb88d31422139c27a8b010a5614c429981f9171e0aa424386a10b560a2c14f85d517562044407850d08e2021c349803b0456042c4ef866d016a0ffa085c4ef09e613c45d08b95171e0aa42d5829f1602234c2998471010e1a4c129874b007614344078811048e042c5d08b491696144425783b30b5e1fdc208860f07f620ca085c27f03ba2264457869f0d760b5c38b82bb0e3a04f205ac60f011b049435d40878a1a2e3c35e85030c1e057c34f813d11462102016cb9317422db45cc8239172a01bc043820b172e091c3f9826d035e2e3c06f824d04ba13cc3dd82511092139c34184f50cce1a647768e4f1c16189c71085730c560b643c28621058222d470c8e2f1c8a396c1a683790aaa18e43fc88b31c2a1ddc72b832f0fea3be478788b10c7a3f3c27782d7115e36f417d8d331e7e09cc4698f69142240a42788b011ba2153c01c85c10bd215347718ef51e1622dc79c8f4b0c8a17e43e882f3021616143e987db0bb63eec1f783d707ce1d7c7a98fdb0cc202346de8d490bd617b476b879b005a0952046c5ef1e6a3d1c7ae87a5011a17d42f88f2912f227c456980b482172e845b68b9904722e54037808704162e5c12387f304da06bc5c780df049a13cc3dd8251107e212410684ef05ae13c444b82730cbe234c50884e71602054c10684f309de2db45cc8ba104720934037820b172e06bc5c787bb05ae22bc17d8001172a1fcc06f868309e2225c136865f1422139c27a8b0112b209fc30486c3021605e40fa82790af214c410e8b8f0a562eac238815f040a09ec01b410b8c1213cc27782d7115e2e5432f824711a6284458085d3021614345618923120a188c162415393e2054c5b08ad3143615f40c7830309a1054e41f88490a6222bc17d8b8f0fe6234c27784e7160227c42d78b6115a60edc0c78a970486062c37f842f12462acc03684d10e7215e42ff82210162054c01b430395662ae45d642c591061a7a13fc89d04a509465ca86830cbe234c50884ef09ce13d458085d50d7a228413f880d10262044407850d0c1e07c4597866d04be088c5138a1b085e00d4367420d96da2e64037820b172e2e8411c824d09e606bc5c787bb09de0b5c4578b950fe6037c13688d309ce13d42788b0116962cec28884af04fe212441f820d1246249c21789dd00022e5432f8247142213bc2738b0107662b64569818f1566133c0bc85d304a21fc434f81910c46094a13fcb950cbe1dec0bc88b8835f13bc27384f309e206bc5c9425d8fe6234c50880b284732db427882c509de13c419c8b950cbe16142b384a516da01bc1058b9714222e6427384f516021fcc5a5827f0fe6197c50884ef09ea13c43d887b30472182412e427f971e18a406f87eb0b021af42ea819f0c1e182434f83b312b209fc0a142c584122e4a14fc6950c121af213fc74b113109ee05885fe84bb2e3c06f882b0d7908e642d825310f62012105cb9909de13c411f408797420e6c5c984f109de13d427984e716da01bc105824717422e641228b970472097444b88cb172a197c580852b0a6207e45c785fd08ee0aa424385ab051617545d5850d017e04f40368065010e248a135c811101e1a1a043c0870575097627784e709e613c40d78b9284b71c5c12f423b8d261a3a11cc0f7171d08365a38b3b0dfd082e2788b6d04162db45cc80f7171d082e5c982098d6a2e3a062c285053a09fa043c8af05ad01be5d08b6d173213cc27a8b9b018a09340378087076a01042698b930e39) (ReplayFast.packedGroup 6 0x38bc5cb85731c8a396c1a683791a6621743fc88b31c2a1ddc72b832f0fea155431b82fb15a22d945d085b720522d845ae8b991ed23f3c79f8b9116023fdc1b1891517261a646e882c70b8217a42a68ee30a763bec458863d025e2e7c7dd86f505ca061c13086090c2a186a0c3cd5d1abe1c64129827f030e2cec54e8425006a063a162ceed1df23c3c458863d058e17042f4854d1dc63bd437a8fba816b0cf405a892083530d8c1b581350c29063e5588540825f27e446989f1076e2e3c32f902917422e647b48fcf1e7e3fdc13282ef017a20a40798b9f1f761f0c30a86f50c3620142a888f51dad03e607780f30f7605d43fd40e59732121c314824d0f7502ee05d8b8e808b2d94022404f83520b12022cb6d031e2e5c0228ba1173209142d98875173d01165d0818f172e2e64122859117362e445cf804500920a242db83f707420e7c3c180e4808b2e445cd8b9f0a3a2e840c78b97173209142c88fcf1c162e547fb865f13fa16dc1fb838907420e7c3c18fbb1a922e3c43486290d6605d424d87eb01f222ec22386bd0b8a0ecc027812f10961d8c7768044861f06cc0db85af0f05039643f80e48617138c268430980da0c220c7cb6d16ca2e445cd8b9f0a3a2e645d083530b660e6c5ca865f171e11dc07b89fd031e29545288a53112e2e4c0d582a903f21a342d58247049e09342ea81330e6a203c06185fd105e10f406785db0b0a12ec187877b0616120c44d418f86a62e3c5d08b91173e2c040c786a11725063e5d0839b173216cc5cd80f713de27f45ca865f172214745c981ab05521a342d58247049e093435e86c106ae1cd409781330baa222c34f82bb1576063c28544b99e0224f4781435397422e441a98b8f0d422e4a1b0c7d109710d4e5cf8f6920522e8476c8dbd0e9a0b0431288b51c1638642b18e4f05b218cc5cc8b950ae62e6c7e78f3f17223fdc699885d1a9216dc3fc88b31c2a156472d834d0e8a15245d085b7171e27f45ca865f17222e6c5cf851d17320d8c1b0835310d6010430a861b172515267768ef90c6a3eec0228fe31fca139455d8abd03ba0df42a08f0f0a9222c42cc863d1c8218fc72b8647065e3b8477a8f0b116e3ce47a58f610fa21bcc3d2816f1eba17bc7a385eb1e66153479485e90afa17047108593848a129a022ced91b7a1d341608625116a38642b18e4f05b218cc699885d0ff222cc70a85591cb60d343a28ef90c6a3da48148ba117323cfc02282451c421ddc7158e5710a60cbc4588ee10c7a1abc77a8592808b34cc42e87f9116638547b48e4f008a0b1c2cc45938b2622da022ced91b7a1d341608625116a38642b182d90c6621743fc88b31c2a156472d834d0e8a3be431a902917423cfc72088531cae22c4197863d0d5e3b8402288b71dea3ca42c9857d094e388230dcb9903560aa4314868d0fd603e435e4615849e093415d87c30b5d18063f5877a840706ac024828904061d9a264c4cf183613222f3cfef0d45177e7f18fe5157a13941be45d38f86142a2e2cfe51fc62ae455988dd13e22d7421787130fc9164e6de8b910b2617142a68105020e17a42a085490b8117165cd8dbd1722164c785854d1e023c0c2f487e90b821e6c2a441119e023c0c40f811080e72e6c28e824d049e108c039839f09320dea039c24d05761eec03945af876a0dea2c9ced90c922e6a2c4cb950f661a4c3fb820984121af227dcabd0ea10b1e6de8b911726374434c84fa81cb2e6407282c68adb22dc3c9871e8abb2e6407582c688333bd428f423984722e3a208cf531eaa104420c8baa87f73bb42aa83fa8a870e1409484008a73396c1a645299bda22ca28fcf0b116d13d672084f489f7153c01c407397360c7c0394203840607c2177c7b305dd08f67a98f5503ea1064208823c86df0dbc18b4171942205c227acef51cae0cbc77042578312095a279c3511fc9011677c863509463b6479f8ee10c763bd47a98f550dea27447808ef90c6a128c76c8b9b1e7e3b8431d8ef50836011437a44ef8072385a273c2f30f4a1bca26ac0390b8110ae7a98f55083610aa25ec749157a12f225cc6f30bde05bc3d244898b261222252c86f0bdd11862f4854d089317ac42785ee86930d2476b44379dc63bd2215c9d10d5510862e0886c882b3c2c45b8f3287f73bd437a43f3800a15021ebcf470f4d0f3e72b832e875300e470b8e2a86eb2e6c023837506a50e760af8baa86f70bfc16b435f8c9a1d7c35386a286af126c3e1873511150d4627184e504a905c61f58170869f1ab409f416f9e6a3d1c35f816f1eb9071e05887b881bb019406e81c685f7294436c42c58492180213dc749157a2a6213cc7330bb902ee05d875884e717b41b285ef06ee3b5a137c5eb0bdd09b643d874e84cf0e6c22485fc84bb1ec43d9825281131d645c7402d81121a5c01642599c6e099c71c402d97322e5432f80890fe613c40168b9109ea2d945d0843709de139c2798b9309622e5c3de89fd0d261a543f18b8f04a600ec0a186b505520004454822b0dde091c15d8b9b0baa01941ac869f038e04b430a888e819722940654251873a150c79f85650be9090e78086791e05090644f86ee81132d94044419d9722184c575819c8267134426785851111032e55d8a98818b2e6407b86b4815f2af442b4089805a2e4404488431729022606282470112))) (q (ReplayFast.packedGroup 6 0x197c11d807316022e440228049172e2e645c981ab171e0aa42db8b9f172a08ec32f88d304da2d2428e84ad0fda1a54140827703f216ac1ab827f0516091c126824f07a61d2c2cf88af08462f2c29a852d01ea215c15d87e105ae1754242881109a213843a88bab08e60132039c4ad0fda1a5413b85ab06ae09fc12383d30e96167c4528b6116ba01cc56f81870bae02f433584a91132063c35d4073972a197c2cf874b11a621640c085dd10220b4c44c859a809301245b28ba080930da45cd8b9117322e4c0d585b300e60a2407580490aba0a040818b9e80e70da45c88073061e2e3a039cb91173601cc5ca865f173e14745298a4f14aa0da45cc85b3172606ac0228b97171e0aa407b848704ee16ac0fc828b048e093412785d502661cd440788110186222c1d389fd110e02740678535091a08ec3f18895084b288c352407386d22e44039830f171d01ce5ca84250cbe01145cb8369173216cc5c88b9303562c046308b9f171e0aa413b85ab00e60f4a212c369173203dc5c7436986d22d945d0436986d22e6402289fd17262e440d585b718c212c43f680b2873b1a4c34a825286d32d945c88b9317420da43508b8e86d32e5c02289fd06d2294c5288b950476288c1774369972e2e4c5cc8045171e0aa45d08b9103560da45ca8c61073a09dc2d58b01172a197c1e98b8f173201cc5cf43d393fa2d24456830714462a84493819b026208041e9825f0cd626ba1cec9fd0fda02ca1b5c57d0f0d0da62db8ba086c32e7c2be83950f9d0d5e42f826d04a500e601c8598854b2e6415282450d190c3e5cc85b3061d0d4e3e884e6861f09143b642ef8fc6094c34a89f0859731844f842c585960eaa0fbc7eb03ed0b0e16188b285233c3445b426997220a240d98880844f04bc72041f19726374434c836483630ef442a41a99abe056c6ae415d82ba2e7a0b4c1f105ce18020aec4d117ce133207ac0f3111901165b68044816b16142be84c6808b2e4405a8045173216f45c986d5171d0306441892b0b4d01165b6804480cf35740ae839c808b2e645ca865f008a284405a8b911602234c5c981ab16ca16d44f189ef17420e6c07a8a55158208fc5cf8b97112e2e3c07b82a90d1a16ac033829f0d7a00ec30786510b12097c2c28749018215aa07acb65174202d44f789e316c22d742da8b9117322e4c0d5804511a62e5432f8b01171e11dc07b82a9090e12c40fc868d0b560a2c5cb8247049e140c07a8b9513de197c2da8b8f01ee0aa42d5850314221af43078b9f053e2d945d0824f048e11dc1cd89e316c22d744698b01158a1b640d4815f0e22063c14882270c1e091c5c782a901ee234c5ca865f00ca05a42d0882c82d304e40d88168844f1f0c44b80671756089c067826883532e3c07b8b950f4204f433e806d017a0ffc0c881a9104903d642c870315be03d40c7813c84d316142ed41b1817a0bba0d4c18104a5063e5ca865f0e321c6c0854169867a0bec2cf825282171ff45ca4103972206ac13486ea81eb2e7c5ca806d1796019449087c30a1a1752033c24f01ee04240818107067a1684187861501ea019c37c86fa8183155c5cb8b4b019e2e64126824f048e0e6c5c780f7172a197c508808f021619ec34f84b30bae1fac05e850302d203020c3c69f10061ae2060cb99049a2e3c07b85b30d662e5c047839b08ee2e5432f80cf1696155c0858171101e19d4259818705721fac14580c1027e0e74281410b973e147439a84d1021617f20c3c4b30fd6175205acb6d16ca2e842db80b517322e841228b910b222e7c1fb83a1073e1e0c5c984b1171e059e5cc824510d2062407c412f8ae6388a05acb65174216dc5c880b517261b545c7411f9fc63f9425584e509c6148a05ac0b51b7a1d341608625116a382c70c85631c9e0b647108e2f172a2e5c2b98e451cb60d341bc8b65174216dc8148b6116ba01144fc8f691e7e2e447fb8d330cbe21743fc88b31c2a1ddc72b832f0fea2e4c34c855505f618dc7dd8d491ba20b1c2e085e90a9a3b8c29d8efb116218f408f89f90aaa197c8148f691f9e3cfc7fb86930b8a1bd477a8eed06c604ba08fc1671b7a1d341608625116a38642b18e4f05b238847178b970ae6391472d834d06f221743fc88b31c2a1ddc72b832f0fea155431b853b116218f477d8b99171e0aa45808b9f17221a641b1836b06d2061c3f686950b561a3409686c904a600ec1238615017a1d2c30f882d10022b7c08f41879a923eec2aa8d330ae6234c7b48fcf1fee27c42e2891b122a1bd4339827f05ca00ec59d8d5f1aba063c30f41679dda3bd478588b71e72061c7a585ed0c8a17e40b3418f95be10920c3cb65174216dc8148f691f9e3fdc6af8d5d0e2e1c442558fbb0d5d059e3238360823f109435d40b596ca2e842db8b91016a2e4c36a8b8e816b2b145c881b1172e2d945d085b71732011446989f9172a2c0432f82fb171e061c3f689e1023e1a4c0b3825303022e4c154868d0b5617742cf8825102205c45cf81a90169061e02289f91b7a1d341608625116a382c70c85631c9e0b647108e2f172a2e5c2b98e451cb60d341bc885d0ff222cc70a87771cae0cbc3fa85550c6e197c5b28ba10b6e40a47b48fcf1e7e3fdc2e282c5008a27e446989f114362e5432f85c51a922e3c6de874d0582189445a8e0b1c32158c72782d91c42) (q (ReplayFast.packedGroup 6 0x2422d7cb9905761eec35a45a98d36092a19cc5b716ca0ce20a6cb8f029a11c409f45a39ebe1e922cacb9f05da202206dcb8f01b6092c032812c88670824219458380da24722a6c847173d00c603a80308a772e6c464882285131fac14486bc8a37092c21183fd8e861f2a03bcb9d0eb60f12030ce150e7e38c436e404b803e0064058841707f900de025803700ee018c1e2404b809601841e244098cbe27f4360407994462374456891c80e301e403883c486e70b8c5cf40d9881202c40a380d881d721743108dd90a52385c1b980eb172913ce49887d480e70e0c03941c7971e051c0e3418f9c46063a177c2ef1fc508c676b85ae8453378c6f28b93046208a226fc0bd0271132620b875688f7146c2c144598f021dfc2ce43b98c260a6a181c3b906050e6603f807b05f1020e04184ca85670ae4159432b87320caa227c4a30c7d0ade32a879e80130adc00444218dc61eac12f429d853a168a1fdc68b17350f36399854c86eb28443098466859f070c2dc84fc845308a412a418597362354167417382e6061425442b38316083a05dcb8f00d60acc05d436386c62e6a1b6c919122a09a21b1c36d119224cc2d443538b1a2eaa189cb9b18ca25640a181d9059d0b1e2c6847a81772e3c23e80ba84d32a846228a9c84071d1427940af8e9202ba01ecb6d0079077e50885b483bb3c3c242412390da15cc5ca40e5872e077a021cb950bca010a01ec03d09be255c2db8ba0808b155476c40438ae621b201ece4f17222e4c34c8dbd10ba165c2948b971c421d341608e1b1c5e1b7429c8045058e1efc1e787f508423b8c29d800b0ac60de477d8635090a37440168ff7008601144f4803c80872e7c7dd804313d23da2021cb9b1dae12cc241894d1e7e3d2c32285f906ce3f3c4ab9029172638845cb83530fa214d43af86f31fb61e9433085e7129a3cfc0b78b9b11a63b5c5ca85731c16255c5d08c651c9e2e4434c8dbd1fc63f9455d8abd09ca07747ae8f471e663ca44bb80e50afa3f8c7f284e509c2138c5c88b9903560a2402180190136047c1e686890246113c22c870304421cea072cd330a820d946a4403d972e38845c9802d008a393c5c8885d058e10847fb8dd1172a382c34c8dbd0b2e14a43df83cf1dc61d341608e1b1c5e1b7429c87f50a763bec005856306f218d42428f69172e255c8148ba1129a3cfc4ad8b931c42080c5c98b9f007a34cc1bb8b910a3a3eec7b48fcf172e15cc72786991c4236f41b1826906c62e4c01e865f172214745cc81ab171e03d415485bd0bd21f0c346837b0fda03943dd42699db20dd42a884c90dea06043cd83131a91080e7dd8fcf0ae6255c814894d1e7e3bb477a84c90bd63b641fd8fe31fca2aec55e8594807b2f2c5c8851d173209a4101824f084600f22cace4f17221a646de8b8f1a921b5469985410bd913267dd8b9f1f9e0a442418f4b0c8a17e42ca4045805a0112101cb9104062e621a9cf3f17363b5c1a984b30992190a1a9cb9b1dae12cc2d7848302de3d2c2fc8352807b00f430a45e9849a093c21186148bbf1fac144865f053d0cae195837a8b8b19ac2eb45bd9732093c077868c8b6b0a7c0a145af9dda1554137410f926a043a2d3c0ff0981166e70a87768b2b191c3e8875f0de63f6c3d2866102de1a8c2f785df1fdd10867108421172d03965cc8b91002e05d4126849101ca07fc3f588a103e516260368676825f2e7c5c88177099e02140f9406780ce357a039c885025e01ca1d5cf5d075515a60b783aa8abb15041a345578fea3be212bc7bb171d09265cb85910492095a2a6c7af0d3e17722a4c24104bd14be59f889286ab0d541b845238eee0f3a285c31b0f81140e086854e89e73be4278cf0f08e5139e28f8291103e17ac3b1886c88432e5470585730841137e278804489bb3b5c25944c989063d2a012c0250495130e08f8fee89773d347b044b38aa2155428f44a9802e004c3fd43798c620de216cc2d906f1129e318863289170b643194355893a0d52242c8b10c79120e4588f3888e722c479b4311862222d2160c2c111690d3672e834c887b37bc45943d3969616545cb416782ce1aca1d7c89517390da60ae83ae809301245d0417182e22e6a133c5b304cd0c061808ba086af122c5d0420b8fda082a197c4a717410a563f58294809f126c02742db91aa19ca0dbc2db107505f60bc817c82df05bc37340f5836e03d2187c4dd09be0efa181c03b06ad0be62648b9e85df0c0c7f242d38bd617bc79a423b85f20b5a022cb6d0089061e1938186844f1d2c0d741ad83023fba0c7c7470a99061e0d6888a830313cc7f141039fc63f9455c8fe509561c4c55984c281d7089c3df40738a5e0cba022cb911726011403986a1171d01ce5b28ba0808b01cc5c88b93008a2e6412281ab171e2d942db84b101de03cc5cf81670f86005c0df407396ca2e82024c57d072a2242022c045030201145cb804914222e645c980730b6603ac5ca865f171e0aa407b85ab020506065cb85691729040e11d829f007503ae0398049172601145c78b9901ee16cc1548b950b5627bc5ca865f172e284434786bd0c120d5c3a581ae81872e5c3a587b10bad02763e1833880e72e5c0228049142201cc5298a51172a08ec51182ee80e72e4c5cc8045171e0aa402488d3172e2d245088b9103562c0413685b7172a) (ReplayFast.packedGroup 6 0x1b0e27780388863126421845c7928e2b7c57d8aaf0b8d04ee5c780b10f4604ea35fc6330ced04e61e883db02711af62ff850a8d63126c2a6450b85ce1742268cb9d05da15f41e543c3973a0bb42be83c288832e7c3e184d088270e3c220850a81573d4c7aa841b015627444e58412894b096425242ef8e2612ac38a82ee88e713c439184728d5f2c0403c46ab8f3608a2354c5870aee15aa353c3491c1a0182040c49301011a965c782a90bb113161c484c48d472e642d9858a8d371c4432c86ba8d1f3b8c2a8468b845213ba2e7c95b12ae159a0c7c5cf031e175a0b7cf3f02dd13de27b87948d13077433684848d0f140c26a4679888e135233bc4f108e619b643e8ef48c8b170443641d9973607641f98252805f091401746178b62124c27e45ef848a18c215ac179173e15f415a4149971e05242f744df8c2e137a2c4c589087a37442a7458b973203dc154827688c3382c5ca8851079e15cc71184d48827096423042d385a63d1a206c4d50da61702202c5ff081a104c11043858a9e1352182c06b0609043e087869e86671a4c199436f9736184c501858a80c72e741c28737080a018c12a42e985d20dba266c2cd18061332086c10d087a374428146278b2e13bc3368dba85b3189c16c43878b8618542b18349070d0a9e1ab82a688e73c4423944839e22120a242cf11090918de78784828c4b1fd431246338fea3bea310c7450c490f3e72183ce86230c4470c400b8622002a160c2c11c3118561608e1a8b870b0400545998e4e16622e0c7270b81165e3938e168b1321742cb44a990ba1882086c10d0b2d0c762d9864481030c7404040eb88461852039c0eb00e5119e2838466892312a45cd43f387e62e6a1bdc31906f5114e24d849087fb2cfc1fe403f863e00fa14bc66b0b8509b6229829681f7234413640f181e203ea0b9c1bd02e5106608086368707013c0df42d98ac60e0a11ec5891c9e08f470d82d90a72382c03043878a720b621c1c63305b10d5e086862086932e5c710857308310b461da8356847b002c70d8562846f0e1c168423586923b62118c23d046a08dc20841238706048a108c23117350236090808c831f2e4c15c818b0421048e091818e8abf1e6c0d4855f0a81119e5cd87030a121aa4233449789ca2c0413441b5836a125a1d1c957074513265ce8389099108ce119891c8b87197440889b70b8519ce309816a8cdb1a645c9456d8ada147a017c5b70ed100a601780288c971e443258ba08bd71fb434b82768523147c148887d0bd519a603a809f0785109e50c84268953284425445898582188442e4217972608642c482168cc30c740e180808cab1c2436146498fd620dc13e464588f203dc1c784388c7b16ec1aa463b9abe35743cd8711109d18de08488208c6b3d4c4e38f5480e32e6c50884e6800f01c400344c7973a00b417884c68c67018429c463196ca2e822e4c3b70111169629a82c68a4322ac2e442978516169429082968b6b0e2412582bb0b69189631a863710fa3be230dce0b00c1166e2c682388a9f21742a740c181822e6a200c147028b02c40a242c396da0b0c04ccb991c9e166c1e740938126026420046019bb214a21a6c539069a166c72642b793fa1a4c15b420d841a2e62274ca9b18da2a62273cb9b0c261f7a0cecb9b11a62e445cd8aeb033912b64fe80b2883338bc72243b995d60ee21fdceed0aaa1062117c7ed129a12b20cecb9b1406184c0ce83fb045d111e3d58600808f2e4410f804709d1109e4fb82ca85a30bfc33442338256249a116c22d04422eac11982d080ef2e7420b807687e72844213436b86d62e82042c79b0dc60fcc11440818a0e14cc27e407b810201ec304407f810a01fc304443185c60caa185cb9d070a1012013c8a9034a009a16ec507005a13f211dc2dd047501be223806f173503a616e883881c7038c0748871144624720bbcb9f0afa0d44185843102ee0952185cb9f05d60c2a131cef50a3e139c781425984b2098a30ac7c304960ed41bdc2e106f506ee0dd832902690dd61ba8b9a84c715cc3b18b970006098c12a456f8cba170a136ca5104d90ff65d083d3169215bc1228b9681cf19ac4db89ae807f039c01f83fc8c132e4c10b8bcb0431180e164803b10b1180637181530451128658084a115b50c3e18786ac8b3709145ca8e0b0b35124612684908bdf017c09645ed8b0a2c6c2ed45e98a5614c45d544978496125c24845e797321d0c25845e58c06188c157452f960214ba2efc01f06f9139e28f84e712723c02149c66b052626ba29ec42f0bad14963d2840b1eb913ce38982ee89bf21ac5cd43538b0e0d4a02dc05b049513162db84c488bf11dc41743118622378c160874d1b7a36ec5fa8de488af115c22f445d973a27fc22e435b8e061492028cb9b0c2e0142039c073172903ae1ad80ea87fb00441fe43fb87f62e42159c9f90bbd03ee07d82b2895313cc5cd4173801e05ca136c94f04d910d600784a881b32c0429e409b81360362217c2b909bd007600e80190451007e011801f045101be36087eb00dd0ffe21a842f07fd14461e9851089bb13745cd42b397220b2457582b28b03110c21d822082a305445ca42b38e5e1ca2150cb8f08f201ac026422d843a08b416841518cb21602003c2a102a2001a108c2b317da08422dcca5509262c0430f45b5812e))))) (q (q (q (ReplayFast.packedGroup 6 0x444278851f0d6e3ccc0d6c7d11e8e0cba04dcf3f1f762e7c04184cb1f9e07d41be81790a3e17742fc88150fa20dc443987a70cb63d1c0cc8f3306aa3ca405c809b035a181209fc3e707de0c3c09f431397222bac58083eb124e248c4f0806d0242172412f80bd1106195c294890484cf1cd413340ad972222bc45182d70682197c2ea8813101a1a7c3088121015a1ea41ff4147971e2e5c06f88dd160222b45a4894d14461abc21280e700da04b40a387e9022609d421783bf07d20f5413d8316822722b45c78a231692253407386af00da2c0446e82330d9602f433780890f8a11dc08984ac84f3203c13c41178c6e045c336411983ba1a2408bc5550f2d007e5b2801e822b171412f401f96da2e6400f8b8f01be16c435a824f0552070c14083e1173a2e7c2be83890626045408b870b05c60462197c7a706e104665ce838917322e3c06f85b10d6a093c15481c305020f842d780db00ca134c08c84f9078e04e42ed426381ba20d200fc01f173d025e76c8262803f2e745b68b990afa2d9400f824516de0cba00fc0971e7e2db47278d4906ae2e3c3508dbb021a18541a48539070e38845cb8573003e2dbc5ce8b6d171e2e6415480df05020e242be8767049a093c08d8312838f12fc0c08471038d0c4e5ce8b8f0552037c096831300ca0c0200fcb9d07122e645c782a901be0524205857d1fee3cac6a486a11b76043472781bd038216d400a849905c60c04266875709920f6c2c683130806007c371814b1dda12046e884a30a0618fc7dd808309de1b3c3ee847317363b5c35b8b6f1dc20d9c1fd8e0b1e6613547a3886d075608442b18370812f2d945ce8389012d0f2620e841f1755025e5b68b99171e0aa406f809705021154035812d0dc6046408a83df079111565b68b99171e0aa406f809705021abc036812d023204541e483df07aa1b2204bcb6d171e1a8404b8b9917222e6c57581c50b6e2e740e081bd072a15f427687cf091a0aec17183dd0ead025e5b68b99171e0aa422a803f00d62e741c48b9d012e152c180403195d61c0c0184455973a0e24357806d173a0bb422a857d16da2e3c5cc82a901be134404b857f03820f74180457f85021c2c09645638be20e2a1b8cfbb06e1085601d82148aa73eec18885f10c8e168c1b8454b971e11f41fa808889d71b4c300444b8172112c3b944a78332129a25ac0b906a90a9e08686d3054d0dc67e1837086bf18fc35b864706bd129e2538354893b06643e8849d06a9129e30280b8893b1dd405c43719f760dc4378860501720d542a9848f9f9e196a244cfc306e112067768639008a18821c5cf5d071510f62fb8fec8763123c7ee438d8ebe193a1b8c75f1fb90d0e7a68f6286233d2c32142d59e963d8a15fc5c30c55073e2e18562833340a430c4161a052187205cd0290171002e24083110e9a37642a7843d1c2a156429c886109e23d2c7b087d10ebe3f6c71588511dc23bd428f8f331e8e3d743d28fc31fae3fc42a384890016158c2538621094618fc323865b0aa6058424e905a82c30dc40b08ff70b761df20b0c161071a206c43b87ff0e420ec415f86d105aa15fc2a58ff9033240542759008833312d48104161833240ac0b090388333073c821834320ae066482645838f1e2e4a09bc137173514863048582842b14841294141828208522cbcb65174101d603a8b9c899b0e24354410982122e52199c9590665114e2668b9e8633165c2cc4237863208da0d9c1b308a500fe006803e88e711cc37545978b12165a1dcc3b9172113b6580861e826f2bac09b4019803213b2217cb97169210ba294c60b0f890a9e15385288a2f128c320447f97363b5c23f4215842a084c0c582b90a2d160e10c8b010b051ac602f821889e71ac45cf43478c760d1a177c4f30e1e0bba2b6c60f0ad91bfe48f8c5f124506ee03281ba825304a437f440188fa01ac20046ff889a1342182c0b7060918d65cd8aeb0a750c4e5ce80db05c61d5c1e883db0f7102465c78091016e045409f415592e60c4a058cb8f0162055409f44ed8036047a0f5c4ed0c6a10ac308893103d5080e76b8b9b1dda1554101453b973627e429d447f9dc20fea004c47f0011191632282108df32e841c484ae8d9f382c36746e3860a2e3a114c6e30f5608a22fccf3f0bf219b47a546f59e7e190c31f8f4b08163ca414d466d8c6e19b424144a59abe1c5c6ae40ab9db22e6c7768f531eaa07bc05589cb1e021292379c3eb10c6097a1e6cd5f1aba06a438b842a808718ec0214109906e040408483cc8ddf37442a746eb9dda155c36f46e7809e0ed22b6c7170ca9016e198805a89ef3b8c77a856c8833011409240239c72106471b40218046008427b401b81fe040408840198032006c27b46df89e2011414d4229901608a236cc4d50db1154676b84dd0aa2120a217c675085e0ab20b7c16f0f491b765ce8f2b081621921a6c6150c360d3236cc86d04210d7e3e8902906bd1a1e5c88dbb0dc61a1a36ac79b035205da367c03908c11b1e1488f328ceb2e5c5a486748d7f01b40c58738833722b45808aa103360c1a2efc2e302b90f0e28f848284c73b84131407585da15f403a4097973a115404b83c288e7155c23942639db2098a14dcee10d7d098e14d82630dc6135214dced917363bd4131851f0bbe1352093c76f04bd048609381210535) (ReplayFast.packedGroup 6 0x16140aa85110c82176c056858d1e7e17e41b3864d016a3da43e888731fde058431e80b90a8e3fac7eb8fc30f4e3d1c04d811b01b502d606f8477066a10fc27f852b059d026e7998f2905c6262c23385d481232db47278d49171e1a846dd810d1732037c1548e0b1c2a0224222852306ae185403085391dda155c00d847f022e007c5cd89f917222e7c14087eb172e1d9c1238279047a120408c824f049a05247fb87bd11a62bac41180ff0dd220442158fbb164a1774320815505f6026c4088b6d171e1a845c88b9b15d6007c5cc82a9093216e406d82c908b2053c33180908137026c1cd8389076a3da479482610c8e3ccc07384bb1e7e06b204dcb9b173e2e5c4fc88d315d6208c3748b250f7a11fc7768557022e3fdc0aa82fb1dae3b8405a409192fe15ba00dcb6d171e2e6406f82a901120a043b3824f049a006c1cf811b01b5006e04d801b16da2e645c782a901121d9c12780dd093e09341e08b010b5e037c140828d173e098c1708b650a5614c42d4889704721ab436688af00da11c40a684510dfe0f64048409b80362e3c5b68b99055202243b3824d01ba16bc1278b0101be0a04146867f11ba2d945cf8b8f01ba127c1e0850704c60b8444b852b0a6216a41a285e9047222bc1bf8840812324cc141401b96da2e645c782a901121d9c126824f01be0a0400d80110236036a00dcb6d171e1a845c8801b003e2e6415480df011211145cb82810ece091c3de877102862374126824f04ce0aec00087c513fa046c349819113e202f43ce401b96da2e3c5cc80df055202241408767049a093c00d80110236036a00dcb6d171e1a845c8801f1732037c154808905021fac3b382471f762e7c5b28ff7049a093c1338f69088a2e5c13c8d491b76043411e8e4f06ae185470580610a7212047768e150a46155c08c8e21051a19fc0a482bb0f86000444b81131e7e006c5b68b99171e0aa4350801f01be02243b38281048e11141278b9705762e7c3e18b9116c22d7457587eb173e0b8400088dd04f21de404d809102f222bc45d834105ad026e2c78b011722197c08d83b9056204b4409880d00da0ffc3d486f280373b6477086f51dea191c00d830f0bb616347e783810135039e0a188dd160222b45a48a23084a02b411986cb04be19bc0f282148137039c09f409195d62c0446e811b025a01b437f891d05b60fac4ee89e10ca2180a044cb6d17322e3c15480df029235243508dbb021a08f472783570c2a382c030853909023854776801f1722070c0e281bd03823fdc1da8b0111ba2e7c7dd809b0c9206145b68b99171e037c154809b04fa0a1c14686a1172219240e181c5160206f40e083b511ba3eec5cf8ff7029235246dd810d047a393c1ab86151c16018429c84811c2a3bb400f8b6507ee16342c385911f9e0e042918557023202245c780df08ee024413340899ed2022479f80e7027e3b645758b5d16c22b6c1b08f2909e20c44323864d03320d5405c86051fde21cc3e886b71ea610ac1ed83d10242051a0c2cb9b1dae04dc2aa8aeb10c210ac08f8adb0b7211ac0ee8361047e159c79485231f9e13c423f86411e6612ec1b3864d03320d5405c86051fde21cc1d58f4701123cfa0a3c83d03d504fe2ab8ee10dea3bd4323851f0c9a17e424e40e7838e2e3a044c6af07ea0fb4036808881372db45cc81c3171e1a845c881c51602037c0de81c1076a23747dd8b9f1fee0aa40a48d491b76043411e8e4f06ae185470580610a721204776801f048e0264122824f0576155c08c8b970f86000404d8b9b1dae11fc5758ee1022e11ac05a87330e5102d65cd8aeb13f21ef429d80ff0dd23f3c260811f0a22055432080ad1e7e17e41b3864d03320d5405c86051fde21cc3e883ab1ed23d1c4f78f330ca23ca43e2898b030902b64568a2301cd026e5b68b99048a2e5c5c786a1048e2e4400f809b108609e204dcb6d171e1a845c88843013502ae7e7887281372db45cc81c1171e1a845c881c51602037c0de83b511ba2e7c12787c316ca225c15d82e1048a2e5c3de82470552007c04d8aeb01562d745b089e70286277405685e50ce2249c19e810f00da19742c785d50bda1464289859a81572e445c78b9916ca2c0406f88dd173e0b8400089f915d62d745b080ad01562e7c5c783410cbe1754408850d124601b4090812d04be001444183bf016a020a055c2d7062619742c788110ba216142ea81790bb6146428984530b1a04fa04dcb6d17322e3c0de824f04ce3da472782a90d422e446dd801f01be382c0e081c31fee0ed41238d49021a0264122823d06ae1854030853909023bb42ab8119057600045cf82e116ca051c79f87c3112e38845cb8fbb02923b6477086f51dea191c00d830f01562db45cc81c3171e1a845c880df037a07041da8fbb049e099c7b48d491b76043404c8e4f0552007c7058ff7048e091411e83570c2a018429c84811dda155c08c82bb00022e7c1708b65028e1bd43238ee11dea3cfc3e18897172e15cc7108149061e176c04d858d0a32144c19d82391e0207ec28f8de31ba217e428187d109aa0b4c1b840ab8bb6026c16b858d07ce0fbc28c8513069d006e7768ef51e7e36ec5c88f531eaa106c205842b13a208a4794801b09e2147c2fc8f330fa23d1c2a980ab09aa374428142d390da0b4c3d3430f973e16142be858f1e52)) (q (ReplayFast.packedGroup 6 0x30c5b28ba083ef0bbc32a860f03ed082e32c87110d8107de32a84df0956047c32c821f03ee1b020f9c4df02d1073637b85ea81872db4061419d8df606720e5cb010de506760b5867b04bd030e5b280c282f705ec3aa40c38b6e06745cf849306d606745cf8493173607cc0618b91172a2e642db8b9d0d06082c0e581cd037d07ce0ce85b7173e124c1b5819d01862e5c5cf8b951736280c5c8861310860ac424985b7173a197c341829f13ce0b4a061c5b7173206740618b9f171e0a940798493047e1b9c5c940c3973e067424985b706d62e4c5ca8b9b173206740dc85b7171e18a45ce82b30cbe3ca47dd8b6116ba2b345638e4f0952382c16083490a722e5c2b98e21173e234c24987eb14061ad406287f31ed219ec34188a1081236f42c48e150a463f3c08181f30ed6253407d8b49060609fc165826b134a030a0f9ced705363b846de8699095206142458621094614245cd8f3f0dea1e1c32385850c9a05a410f842b0d6e1f444398fef003e3fac7eb8fc30f4e3d1c79984b310da1bbc26a41a585560b1a0cecb99034a2e3c5c98b951736280c5c8861310860ac42db82a9033a1a542f5803b038a098a0d2cb9f171e06942db8b9b03e62e4c5cc82a90d1a16f40798389013907ce50188cb173a2e4c059cb9903560aa435185eb016506965cc85b7172a2e6c5c78a03173e06941c48c150c960e7c1d08b9d05f61e0c31482b317262e6431487eb173a197c15481c90bd6126c124820908120ef412e862e834b2e4c7278ed7172a2e7c2db83f70b222e5c2b984a91c420afc2458fcf0b1a2d845ae8b8f1e7e3fdc5cc8b9b0356016415486a30c521a342de85eb1ed21fac14580f31c1602743e182c1173a3ca43c383490cbe1a0c20488a11f76161429c877b1b7a0bbc31081790b12128c70a852305360d7c20882310a2a07ca0cecb9b14062e4442186130562318427387b515d60674339867b059a2b440d242d785521d0c13b41c985ae2e620d2cacb0392069412f430f88860a2c23d43058a821b54451826885b72e4c2548dd10176382c70a41d99722210c5cd861314060ac432f829f03b10b5e3dd82a90d190b1679f840b05890b4e421865f0f0e20142c2887b0dae1dea0eccb9b172203c43098aeb03b1037679f80dc859b2e44164819c8563194c22d429d8c26210c339869b0fe61a9214bc4e70a810a362f98524850f102c25d42838816190213ec9a713420b2a133cb9b1406234c2ce426395d613b211ec2e1092a0b7211cc3470a3d051e26b8254822736ec69986870225037679985f91e8e0372054cb9f0a2a132c16680a909b2095206ecfcf1f762e7c3e888730cb6051c06e415588da055210ac21f0d6100962118024826b2e6c4698aeb06dd03f60d5831b00d203f409a41eb973623441f94157807a084a0a4cfe31fca136c0c084e102ae05220c8c5b1032107961f183f10ad504365d081ad07ea0f943e1856a8047043470a8d331c5621441e780230225071e07581ad971e0aa407783048323124c33041858582073a01acd5f1aba150438c803482b7056c096415985e20af44c683c482ab10ec21c414f85e200b20a6c0f70825052e45389ae829305645d541479ea63d5420d819913a2112c1aa413f83020d7a09bc4f71e6504866a48b8f1a661adc16a8f471e6613dc1e68122823718ec09141199dda10641b241138a821702088c7a70b46106c22485f0806b1c6c01a40d9853a11ba063c219041e031c06c40218dd613c429180210d15006e00d8b651741036e7808f03128212e406d81108217090c40e811081cf2d945d040df929a02b206ec6410f4e191c7e1865b1fae3fc4253401d9f763ccc7a383ab06e221cc1c5865b0be20664137835510da02e426a8605003a130a056cb490159036e2078278817713ac2c440b79fee181205acfef0a8d02762be809c813715f424c8338803f151c00f4091865a1a12038c4d50d56103201fc55b0db1007e0b084b4803716dc5b68b8f00362e6406f82a9003e0a0408d85d8803f2db47278d4906ae2e3c3508dbb021a006c05d83870c2a0d2429c803f1dae18845cc80df0552382c70a85231dc218cc34480910b4a10040a48b91003e2e6c5cf818111a627e45758b650dc602dc2ec814b08fa01ac0e181c503821d0c3e183b5112e3eec038801b16da2e645c780df05521b8c05b809103820ed43508b91003e00fc5cf87c301762e5c5b285d9029e11f4035854b052e159c123842f0c6901c679f86f500e20bfc1958331087e0bc4296836280e33da43238ff71b7604347058e150a460d5c30a83490a723b5c770863317222e6c5cf8b971f9e19340cc8355017218147f788730fa202d45c88b9b15d619dc794836b048e197c421837500e204dc04d40b58d6e1b6c215409b93161fda01fcb6d171e006c5cc82a901be1b8c05b803f01360a0408d85d8813706f40758b9e81232e640de824d0ecd006e2db801a8113378c6f285cd0f5a042a00dcb6d171e2e6415480df01120a043b3824d049e006c1cf811b01b5006e5b68b8f0d422e4400f801b17362e7c048849317320aa40448767049e09347278d491b76043406f8e0b1c2a111429183570c2a018429c8eed0aae11fc08b8ed71dc227e414087eb172e091c13c823d0902046433f81490f7a2bac31a8b6501fe19743748811112e3f3c215811f1f76) (q (ReplayFast.packedGroup 6 0x3bb47278ed71a6612a47058185091618e45ca824505820d2429c886103ba2e5c2b98e2117f62e7479583890816080c31f82ab1a922e7c7dd84930a121be42be8367099a0f4c7e78071173e1424028849317362e640618245172e2e54123884315d604d429b850d05e2057426581790ba219641f58ad3097901c66de82c308fe3ccc1628873091e01c47b48069172501c65ce8fcf1f763cfc4268fc30de23f5c00f8feb01a23f9411f86d50c8901a62848b9903720cd407b830f02aa185c04785e880c72e4c6e8825c80af121c5c9405582260014038405196ca2e82025c04b00a207645ca404b96da012c5cc80c3048a18c2025c04b1ed2030c5ca805100aa2e5c5cc805717362e7c46980631f7615947278b930952374405d86150d4e14e404c8ed71dc218cc0e7848b0c421a242b98e0b1c421a6402d8dbd0a9e135443685510c82191c26e8fcf16ca1dac5ae824d17f63fdc0d58a1100d21fcc5b081f70c9a06641aa80b90c0a3fbc43987d109763ccc794857d00a22e3c23e8b9700b62d245c9806b129a2e6c5ca8b5d0356284406182470fe603cc3dd842713e204345b082e313561e3401e8141031e15b411186b90b8e1a7a034cb99171e2e5c24382b30076089c18140639732015c5cf804b1ed2393c5c98d330952374405d86150d4e14e406180991dae3b8431981cf091618843448e0b17f62e545cb85731c4201547fb869900a23cfc37a8fcf16ca3eec3238b8f1a92016c6de854f09aa21b426e85510bf203743e8837102de0d94794879b0352102c09f405b972a2e6c309868315d61ef40f5839c80972e64061805717262fec5ca8b9700a2197c5cd8a1100961dac5c782a901ee16ac14f83030076089a025c05116ca2e6402b8b9f018616845c9824f17f606ac23a839b171e0aa407b806b009617f42d281f9090e033409e80bf08ba160c23288970b0e0bdc3e184990f9a075c0f48213007a024c17a4057972a01445cb80c317422c9412383f880ab2e4c2998b990356030c02b824f049a0cb402a8b9e80af2d945d040558a12185a028cb6d00a2030c5cc8bfb16ca2e82029c30b0436087c2ff8063028901465b68f2b1c9e3b5c69984a91732030c2cb8e0b030a122c5ca824505820d2429c862109462e5c2b98e21049a01a47fb8b9d048e2e6c5c98dd101760264770829b050601445c782a900d6280c469876b00a63da402b8d4917322e3c2cb8b9300aa2e6c0618b9d0b2e01445c78b99049a093c0298245173e2d942be8a030fe603cc3dd83950f860b8c0ae8b9303560aa403f8b9d06022e5c5a4806b172a2e6c23e810d04fa0f7401b878d07960f1404f856d017e029405080a3032a0594231818d08ae182458080d3043e17fc13d8163000a14fa02ac48705162e6c0618b95173a01a402880531fee3cac7278ed70952382c0c2848b048a0b041a485390c42128c6e880bb01320a6c5cf8b651f9e3da41418fbb0c8e1a644698a0300d60aa47708b970ae6388412385a508fa1764026842f0292049c32684d5033221b41aa84dd00a9015e5c88dbb01e2184c42184e71f76000432387bb1a92044c43684dd1e660a1c3e8812d0d3610845b28371051a11f41b2842f0a81015605c8f330c0a0a1c3b0405380a22e540618b990b2e09145cb8b8f1736280c5c9806b0552091c23c80f70b5601545ce8b8f1732165c06185a101ee0e3c0aa847900a22e541228b970ed62e4c03582a90356023c5cf8b4905421b2405e843100a501565c8861315d604d43d0869b169204c41f540538afa2e4c5cc80f7090e06ac2d0831d088601ac1548245172e093412782470576016c13080d90af600ec0f081d70282182458085350316160c54f85d709c205dc40a82f90ac20eb421640519c9e2e540618b990b2e09142548e0b05820d2429c8ed71e562e4c6e880bb01320a6c7708185091618842518b970ae63884126824f00d23fdc5ce8b9b1e7e102c5c782a91406234c5b2805116ca01a45cd8b9d1732030c2cb8b8f11a6280c2058e4f172a09142548e0b05820d2429c8ed71e562e4c6e880bb01320a6c79f8185091618842518ee1172e15cc7108ff70d323f3c0258f6902b212cc43684d51f760d7c7f18fe5157a01f2028cb911b76184c42187b509ce153c15882f101e200045cf8fbb0f761d0c1408fcf00a23da40ac835f09663f8c7f2886d09c619e2028cb930186093c3a1824d0f760aec03582a9048a01a45ce85a1063a016c2bd844300a2014c02a805703260a64293829501c2022c1ad82190732063203ecd49024d012e5cc8b9303560aa42d2847d00d60e24126824f0b4203dc18e8155011e110c2c180d50aee161c203854300960bf417f85ff00b6086412a807f00fa10b20accb9d05560a0c7958f33058a0bcc79f884d06e104c60cb81a30a7a12da093cd330a9e156c14b8dbc80d301a45b68b9881e32e545cd80f11722210c1ce82cc81b30d6407981e7090d02463f98697090d01a61358b9d173e02445c88b9b01862fec126824f065a1f9c3a08aeb172a210c309849307761d942be8389140609145cb8247172614cc0d288dd00d2099c30b813509ce141406c8159053a04c409340d99726100c203822501b10246061824f049a2fec249809117250aae79f840b0d6d09ae5b28ba084bb1a641c2423f9e7e1b72118cb0104d1081632f82048187) (ReplayFast.packedGroup 6 0x229c15d852108ee01940eb805308520d6200ecf691c9e2e6412284a91c160b041a4853904063eec5cd85551dda3b5c0c2848b0c7221840ee8b970ae638845fd8b931ba21a6405d809908fe3ccc00e8d49007d007e5cd804b0aaa3bb47278ed71a6612a45cc80c300a2382c0c2848b0c722e5412282c1069214e443081dd173a3cac1018283000a2e5c335881101fe3eec4658573049a093c5fd8247003e06e42848493048a2e5c335881104e2091c5a186910bae0ae45c9818b1446293c29788ad02ee087c10b401f80563da43238b8f1a922e641228e21172e382c5fd8e4f048e12a45c98dd10d3202ec04c847f1e660a1c3e882a90ab613544368211051a3f0c1d886f1091e007c5a48b0100f2175c35f821f023e3f3c376402b837214242498b9d0afa2e5c335881104e20e3c1878335169212bc51184fd0d22175c06782b91726062c29588ad042e08742ff83c905d60f2c443858080532e6407b8056803b0a1c3e8828306ce0a341b840059732030c0288b95048a2e5c12380051722210c00e876f0ca6009e082810117362e443098aeb0dfa2c045288026803b00145c88b9b15d6232c5ca88430c26030c5cc805114060ac409a80f1033a0fac5c780010fe61a6c15d8b9300ca0aa40964005972601a40148ff700962e6c5b285551dda393c76b84a91732030c0288e0b030a122c31c8b95048a0b041a4853910c207745cb85731c422fec7dd80051ed2016c6de82c31dc211fc37a85f90c8e1f441b8816f0422018c436400580a2012c061807105860014061805117322e3c07b848705162e545fd82a90b5606ac0fc8477048e09145cb8069173e197c5cd824d049e09d4407859f033e17742c281790566077c17d839d04a6102419980b1017a19f4364802b02be01943e1809501520d4a002c47f1dae012c7768e4f172a030c5cc8051048a12a470582c1069214e4430807105863b842fc8dbd1f9e2fec5c782a901ee16ac23b8b01048e2e5c03481ab0cbe2e6c50880291fee232c00e8d491dae012c7768e4f172a030c5cc8051048a12a470582c1069214e4430807105863b842fc8dbd1f9e2fec5c782a901ee16ac23b8b01048e2e5c0348fbb173e06ac32f8b9b142200a47fb88cb000a2e6c02585551dda393c76b8d3309522e6406180511c1606142458639172a091416083490a7221840ee8f3f0c6e0c441b38bfb055203dc2d58a1116ca2e5c2b98e21048e03fc08381510a82260c2e0886d042215a4439848f03320d5405c86051fde047c02f802b025a02f4105869d0d3500767948d49000a2e6c02585551dda393c76b8d3309522e6406180511c1606142458639172a091416083490a7221840ee8f3f0c6e0c447dd8367173e2d945cb85731c422fec07f81070982157400e400587d60014104808d13ca2482002cb9b119605c456f870316ba2c0432f8a1104be072c19e8005018201b45138a1b09be013435c86bc80e3030c5cc8051048a2e5c02d8069972635240288b990096030c5fd8b65173a3f3c79f8e4f172a09142548e0b05820d2429c8f2b0406102c35b8b9b0aaa3bb476b8185091618e443081dd0c7e00a47fb806908fe3ccc16282f300e2040408284ab0c9a06641aa80b90c0a3fbc4398fba80e31a6479f8b9b009615547768e4f1dae12a45cc80c300a2382c0c2848b0c722e5412282c1069214e443081dd173a102c31f8f2b04061adc7dd836717f62d9450180291fee232c5cb85731c423d1c1628371071617c4108886d09aa3744093406981862e6402882451c9e2e5416d852280532e4c7e78e4f172a030c5cc8051048a34cc2548e0b05820d2429c8b9b009615547768ed7030a122c31c886103ba093c5c7824d172e01c402d82c30dea091c7dd8ee108fe17e41b38dbd1a922e7c28484930cbe06e45b28f3f0ae638845fd80290a12124c7278b990fa215a47b4821107360cd407b82cf10da225c24385310a5617041458066805321cc03e848f0202041440784ab1fde007c7f58fd71f8600a47108062805321b41088f3502de3d1c7b4839b066a03dc1678897011e121c298852b00d20a2c79484110be200a203ec6991f9e393c5ca80c3173201441228d330952382c16083490a722e6c02585551dda3b5c0c2848b0c7221840ee824f171e09345cb807100b60b0c37a8fbb1dc211fc2fc83671b7a2c046a48b9f0a12124c4658b651e7e15cc7108bfb10e6123c03e8e4f172a030c5cc8051048a34cc2548e0b05820d2429c8b9b009615547768ed7030a122c31c886103ba2e3c5cb807100b60b0c37a82471f763b8423f85f906ce2e7c7e78873091e1a646de8d490a12197c0dc8b651e7e15cc7108bfb01fe041c40884c10a82170443682111e6a3d1c0148dd1072d01f60b88ac300fe21b4108807d1e520e242668069060a3da40b78fc30de23f5c00f843d1ba2039203ec04b1736232c0618051173209145cb805b058611fc6de8b95173e124c7dd8b650ae63884705824d049e2fec7278ed71a6601f479f85f11e663d1c5cd88cb02de0e2c7b484c1066a0b3c0a7849080fb3f0c3788fd7003e3fac21e84ab094a124403e82f11ed200b419a82ce80ff3884031402985520e2c7e186f11fae007c7f5843d023e17d410f8f6901ee16ac014850a80fb15547768dd104a101c60618b9900a2093c5c7824d16ca3cfc5cd804b0aaa)))) (q (q (ReplayFast.packedGroup 6 0x29545b28b9f1732382c36184610c4a00140378377173a197c5288a53073a00442b9851d1f762e840d589fd1e5201643c385790aea2e3c154858b0b7a01ac07a86290b4a3da40758583012e3f3c3f5817501ae021c7108209066e019c031811f10da033427885170c8e193406183550172034443987d1097610546a480728167001407a8b8e812f0e0c5d0406f91ba12a46e880bb0c2a073c6de854f17262e4434c80a31c9e14e403e8eed173a2d9400a8a5514a2294c1ce8b9f002215cc5d08f291732382c36184610dd6155c03782451c42018c4368101086e02a45c78d49012e0aa4127824d172200145cf851d035603dc39a839b030e11dc2d582bb040a102417080e909be02c4013812f04a9025e7b484ad1f762d946e88b931e522e746998f3f1e8e0d0c1b3809680df393c6e88dbd0a9e02ec254861517262e4434c80a30a723ca400a8a5516ca2e7c5cc8e0b0d86118437588dd039e01f45ce865f14a2294c1ce8011000a14747dd8ba1035627f43c38585171e162c05986291ed23cfc7e787eb051202fc104877b09be191c0bc82e7066e086c0fa811f01b500465c88ba117262e640d58b97048a20c40278ba1048a095c00881be802b2d945c98b9d0cbe00545cf80c1172e03f45cc8b8f05522e445d085bd000a03d43e1806b0a3a06ac4fe847d0b4a03fc07585eb0c521e1c0ba81b305160a242c2806f066e062c26f813b02d210142ff82fd05d22c041a88a9f06da0f4c2e782ca81fb23740608b9717262e645c782a9173a27f432f80fd129a2d2402b842501be16ac0cd83ae81fb00547b48b9d1ba234cc6de854f017612a430a8b9317221a6405181cf1c9e14e41bc8b65171e382c36184610c4a03047108063172e15cc43680cd1e521bac776843701523eec32381011a923cfc7a38121012f1f4407087a7079a025a060cb9f17262e645c78b9116ca2e840d585ef1062013c0b380f3093206fa00acb6517422e4c5cc8b9103562e740028015063603f45c782a901ee01ac152858b0b7a0a8412682bb074e2e7c5c88b930f8608ec17085ff02ad02a60548827018100565b28ba117262e645c881ab173a001458088dd171e0aa407b82a5030e162c2de85ab172e0aec12383a513fa197c0028b9f0a3a1f0c17080150baa04cc457826915761a7c11989e5041103ee79481011e8e0b543e880fb01c1025e5c886991b7a393c7058f3f0f4e168c7a98f5503de17c44e58259012d04963de89fd073a00fc3e2411b8f7a1f8c4fe88430cbe27bc01f82090a921f1208bcfbb1a6612a430a81cf0a9e028c29c807d089e191c77680050d86214437586e50d6e1f4407087a71e8e040408d841482232d841d580ab01c20bbc3d381111ed102ae7dd83ab071a030c1aa80b901560342086cb8f021a2e62088c9ef0f3d04360d68092820b27f43498433056d03fe126824f01d503ee07f810501f5041e1eb81019dda04da070cfbb01c103fe7948b9d0f4e169c07dceed02210386244848f01860d5405c80b71f9e1b8206cc86d0d1e1054070828701b1027e1e180450141027604e8045013d03c606686df01c2191c32680c306aa02e406888730fa20a1c20a80450d8d0396370843c81c3102c28b40d98c8e193406c40dd90c213c435b83670c9a030c1aa80b901a221cc1d58f4716da105472784f481b7193435b80d981861f441aa887301ab034405c407380e6048c77182e4802b004400a85d2817712a405d8b92816f3fc405b40d39fde0582068cfef016d0336771863281873fdc0cc40c1890a0c4205fc4a3062102f60ee863e815b121431f40a9890a1902051c4ef0ab102861488482813f0a4479a409d8a3e3cd204bc2730231025606d8b9481270b5c5cc408f813a2e82046c5b30299022e13c8b9480ff10345c94039899a2e82015c02b1ba2156c3138039172501f61bc848080f314e416c8480807300e4369831880e32e7c07a851d09e6092a034c0f70e6a117a02fcb9f05da15f428e84f301ea0e5202dc70d0485015e07b87f311ba12b2029c2151725014676c80051a663b8408b8ef50472025a025c39d007f181c340402b854e2e4a014c0f30375009e5c7805f02b5007e421861314060ac200ecb971c4215cc092400596da2e540618b9900a209145cb801d048e00145c888430ede194c013400597362e540618b9900a209145cb801d000a2fec1238b93003e1dac456874916922c0433a82b9173e00a45ce857d04f60c1c52a803b02ba09841b982ba8053232c32f822f095a03ec2d5859f0739007e5ca80c3173201441228b93172e0074407800517f6091c5cf88ad0e922d245808675055a0ae45c7866f01ee16ac13d830709d2295401d81a1034e09842ee85850576177c5ce401d973600745c880291732030c0288245172e00145a4801e80530fac09a401f803a00140618b9900a209145cb8b950ed603c44b0800501862e640288245172e19ac07f8b9b003a2e445758b951086184c5018a230ed603c40b6814a803b2e6c025801d07d6232c2128004803b00745cc80c300a209140028b97129a02b200ec1070a822e545cf804b1a66030c0288b9d1e56007c7fb8b65003a2e7c5cd88cb171e030c1238b9900a209145ca8b97102200143358b9d0afa2d242eb865900521fac2e8817f01ee2e4c0d5818b0d220ae45cd8a0314461dac14f82530002) (q (ReplayFast.packedGroup 6 0x18403c85391dda155c022801d16ca3524043857317322dbc5ae8b61003e36ec5cf857d0b2638847dd80351c9e00440438573171e352400e83891ba2007c5cf857d16ca2e645b785931c423eec7e78dbb16c22d7479f840b017612a430a8e0b00c201e429c8eed0aae01145c982a90f7a00144fe80a31db2014437282ab06ce02447b480f713de117c01f832706420aec047827704ca071409284a11086197c4fe81430d021e24037877a806b3cac37582ab06ce010c43681011e8e0b1405580e11fc63f941c58abb157a138c01a80410be1006604f82ab0fa23bb421b8b9f08163cfc00c8ed90d060384795810680ab1e6c0d4814700cd010e6e88d331b76153c02a8b928083111c08c401f803a2dbc79f80110816374405d84a90c2a393c705806100f214e47768557008a2e3c5cc8b9305522d945808389010e1ef44218d490ae600140d586990b7a02247b48b9f05da15f428e85931f9e38847dd84f30c8e010c76c8a03003e184c13180a305920004454824b0f7609a40208065090e04b426981e30d360cfc17c807509f5010e7dd8b6116ba2dbc69984a90176185403085390aae0014372801910da13542ad8d5f0c760bbc1e1804281471a0c115839c813b01a47b440919f762e7c69987d1003221cc436848f0b82030c6af802705de0352037c98b0ae1007600e8b65174100765c7800517322e4400e8011173e0bb4039857d172606b4038401d9b7a16245c880870ae6393c5c98dd10d32153c70580911e7e004420584a91b7a162430a81cf17222e4c34c8dd10a9e028c727853900fa3bb42ab8045000a2e3c5cc81ab01123da45b28b9f1f9e15f404385731c16007425281a9023e3eec323864d0186009c05c80d110e61f44155809f10da018c7108b6f0b2500767058f3f0022102c69984a91b7a162430a81cf17222e4c34c8dd10a9e028c727853900fa3bb42ab8045000a2e3c5cc81ab01123da45b28b9f1f9e35240918437013e0aac3e882f31f7621cc24780c3004e02e406880b71fc63f943708abd09ca1e9c1be8f47013a01bc00e40459dda02b405e80450dc9027e7768437013d02565d08389173203d42de809481432e642de8070813717ec268409581fe023a048c6c310a102265cc82a90b6603dc22f86a30b7a093439a40438c9a0aac02140199f76102c79f80a105561f4443980e10cb61e9c0618f4706aa027405c826f00320342021c7d10085021e0438b9700222d94037408796ca2e82037cb990b220e241228b9f16de0fda021c8730186034405c802796de0d52010c3930135005e52a8a4f174209142f1401197262e645c782a90022210c5ce89fd0952374405d86150cbe00145cf8d4900862e5c71086a70ae62d943de8ba1002e1fcc3498695073a00ec3f18143000209045b789ef13c23da401081ad0bb20434123824d0116146c26f86bb0d36096a010ce4f1ba202ec705828f10a23eec5ce86950d2600ec1208ba10a7227f42548615039e3ca40028eed00fa2c0411588a90ae23b6449382f110c20a6c37280a90c8e008470587f317262e641548dd1000a34cc08986990d1a147404881e309aa091c17c855b0116125c2af402190da03ec79f8b4901be066c1d740178022010c5cb87bd173a2d945c98b8f173e210c4fe865f000a1a0401f879f0412137c0a18b6f002e0b2c0108ba1173206b40398027049a1eec28d40279732016c04940218042288c79f4021973a197c4fe80110f3e010c5cb87bd007e050c00b82cb040e3da45b08b6f0952393c6e880bb070e185435385390d063b64310884304121a045b28ba10ae635245c98b5d1e523bb401082470132022c3178e0b01120a6c37284c116563eec08b80bf0d6e191c6dd81110f163d1c2ee810b082900860088b9d0d063b6472784a91ba202ec30a80430d4e14e47768861172e1ef44fe803f0286005c16583b71ed22d7432f879f108608245b0810316de2e645c98b8f05522e7c1c3862116ca3ca402d802701621a342158dbb089e153c7dd80210c8e01ba039c499073e0dea037cfcf01b5016e5d080f301de1f0c3c3858507661dec0bd85ac802f2dbc5ce801100862e5c3de89fd007e050c34084df16ca2e845c98b99171e2e7c00280f700b62e640d6831b0f9a03fc07580170219016e02d8f3f16921dac06f803b0336046a02dcf290952393c6e880bb00860e1c30a86a70a7200445ce86831db218844fe865f108608245c98b99171e0aa43cf80f7004e10ac2278b9716ca1ef401f814316de3f3c5ae8b61020615cc7108eed00de091c3178e0b16560a3c7dd80dd00b60252037c011173a1a0c76c8e4f0952374405d861500861a9c29c8eed10c23ca41c3862113fa197c421820917262e645c782a90f3e03dc013842b089e2e5c5b28b6f1f9e11dc0588b5d16c2040c2b98e211a92162c3468dbb0a9e3eec01086b706ce193406183550172034443983ab1e8e01bc6f1822903f6082c096406f8a9e3bb405d83a910a21b9400a404380de2e3c0088b93173e210c5ce865f008501be5b28ba0808716445cc824516ca2dbc0218249037a126c0c481b10869010e2c88b99048a0fdc1d0839f0f76179a008cb6f002100560028d330202010c20a401197322e445b28b9f00de02cc5d0800501fe37446998dbd0a9e02ec254861517262e4434c80a3039e393c29c8379002a) (ReplayFast.packedGroup 6 0x15e42ba8fcf051205d40b98023070223d419b84cf03ea3b6402a86e503e2374400a85f104a2002c7a3838b01c900460068b9517262db45cc8b9f092600445b28468802300340028b910a1e070c30b85b109262e744fe865f005a0b8400882bb00522e3a008cb9d077a2e7400884fc803b00345c98b9516da2e640e185b1172e12c45cf8245001a00145c8850f038616c40278493005e2e744fe865f077a00741918256803b2e7427e83a3098d006600c865f13fa210c08282b103b607f426f884506b1006601d85710249005e34f825f0cb21742009c9fd12aa012c0a140118b9e131a006c00d1729003e4fe894d059500365b68b0101ce00441c48011010e2e3c00b8b4917322e4c154801901da258447288ab14a21d3c55081ed003e2e44421800501ce2a5c3a4801d00d6004c07981c116de00cc26f8001001a024c1238025063e01740078b9f0afa0bb40138ed9046a0d2c03a866906a2029417c818300f605f2013c01701ce021c2b98d331ba202ec254801914a2239400f8b9116de2e3c5c98001002600345cc80f301260d340088b49055203b44b088ab0e9e2a840f68843000a2a5c3a4801d011a01ac0e0803309be091c0128f2b01320a6c72786b3070e18947058e21063e01747b4837716ca36ec2a08fcf173e15f41768fbb08fa352401b85c103020362012c65f13fa262c35d87f700431c5c096401381ce00441c4801701ce00640008b99057600445c7808701da258447288ab14a21d3c5a48aa103da2a5c3a4801d16de2d945cf8b9300261eec086401d800a1abc212812b11da097c06f801c803f021c00b8b49003229444558a970e92062c550896111ca1d3c0f6800101ce00445cf857d000a0bb45c78b9917260aa40d5851d036603e42438b6f0b7a028412586af084a019409581530041006600b80e70022021c3b5801f17221f1400c8a55004a0e2400280e7173200441308b9f0afa03fc19c4025802e039c0088b9f0afa021c3b5801f17220b2442187c50c0e0014176801914aa0da43de87e3073a0abc13081251e563eec5c78573084a188c6a48b5d16c2043c1c48b6f169222b413d8eed149e29547e7857d0952374405d8615039e393c5cc80050672004c4488247049e0d3404c861b1c163884012807d00862a244368fe5086e03c40348f688033021c00b876b003e2e443de87e30f8a0e741648607055e098442180e7173e2e4c5cc80050bc2009c00c81bd038d006600b80e7173200445c78087003e2e44421876b0f8a181c3de87e3073a0b2415785e1004e21645b78b6504c204945c982a900560e245cf8013003100ae5cc824f01de09da00cc70317222e7c2be800505da2d2422087c30032108c0578315115e00c40bc8aa10bf6172c55d816b0f31004e009824d011d009e5b08b5d1692109451188ad0336188c550820104be19640b586c513aa1c34149401f80222e7c0028b8f17322e4c154801f149e009c5b78094804f00440028b9f05da005c073857d003e29540ae8a4f1732147427980870ed600ec13083950ad6032418a817914a61f8c5c981ab04da2e3c1548b490d5e1094456862300da047413d8b6f16ba2d8456083390b7a01240878247004a062c10c81d5172600141078219019e00f411680c7089a15140538668804b032c08a401f802200145cf82ed002e039c2be851d171e021c3b5801f16ca22b45c9806b000a2e6402f80f5173e0bb42be851d09e606ac13682a916922a5c0c5820f043214d45b785bd014211043e1801908460c04064831506ba08840e9844d05bd00865cf805304320d440e882f8803f2e4c5cc81ab173e0aa45a488dd144622b40cd81af084a08cc13f823103160984100805304be2dbc13885bd06a2110200ec309061a0e4431640198f86108c1ca8664802f0084043801d0f7a210c0088b8f173200141c48017003229545278a51046e2e7c1ce8469172600940d6806b05522e7c00f8004804b004400c8a55173e15f41c4833880432d945d0401f849a03fc3dd842304c21f3409c803b09be081404d82b08033005c00e8d49171e021c2b980111c9e2e64002801910a22e4c6e881ad173e0bb42be807300e236ec2a78e0b1a66374405d802b010a1b0a00cce4f0952382c1608dd101760b6403085390c4a2e640088087171e005c5b28b9305522e7c0d6801f000a01cc3a1806b1f9e15f47dd808d1ed211f41bb8389003a1ef46a4840b1e7e15cc5b780190b26093471087bb00860094026886d0302033405e86470c9a030c01380b901a221cc3e882ab09e20f0c795868f01463b6200fc0050a3a03d43e180eb02ea0c5200ccb6f1732008404780f30125005e6e880bb16ca00441c480870ae6393c705801710a202641478e210b222dbc1fb8b9e802f393c2548dd10176185470580610a7201e47768d490022102c79f80870ae62e642ab8045003e29545288b9f1f76005c710803500222e6400e8b65173e11a42c68fcf0afa001417680870f7a0e747dd80391e7e102c6998dd1017612a430a8e4f00c201e429c8eed0aae01145c98d49171e15cc13681ab02ba147404480831ed2191c02a855b00fe21b45b78018806b010c436809f05560d9c5b7801d16ca2e640088b9f1f9e15f404387bd14a20e741c48b8f000a1f3c00c824d049e027200fcf3f0022102c6998dd1017612a430a8e4f1c16))) (q (ReplayFast.packedGroup 5 0xc5b2800b049e09340074007972a00140068b91056a210c0008a23115a2c04119876b16ca002c12380111586001c01d4011801a124c00285070022219a007c00d000a000c24982ed0afa00041c481e50b5200a45c7400b801a124c1b54009801a2e7c001802f172d001e00088ad01c60474395400381ce003400285b11726070c0018081173d000e0038b97171e2e4c154800d038616c45ca8b9d0cbe0004456800310862c044fe894d1446037c46e8927075e04240458247018a17ac4f8400397262e3c5c88b9d0002003400280290552070c2d8805716da1ad42de83e105760f040018b9e800f09145c78b93055200340e185b100022e742f58a23001e2db41064003801a08f4002400180022d945d04001801a00145ca8b9316da2e642d881c3000e210c5cf84930a0e23745808b8f055200ac0048247048a09345cb83c10f7a005415a857d05da0b745b2846907a6219c2ca80130afa0e2400280030c1a002c03b8c3b0fda0e7415e80010d760aec38e802080272b4c008400997262db45cc8b8f001a16c45cf80070d6a0024009800d09260e242be8338802700340e185b1039a2e544218b9d13fa197c10484090f7a2d94009805a801300345c98b6d171e2d940044015848a2e5c5ca87bd048e00342d88493000a2c044218b9d13fa197c16e808b00260bc417085bf0576098400c4011972a140425e8016801715f41c480050006183403b8417057a1d742684009973216c40e18b9709620a8c2c8824901e600ac1684007801a2e4c5b68b990b6200145c8850f0012161c2c68c15173e124c005857d05da2e3c15485bd000e0f042a64007801a2e640028b91005209b4176857d0926143c0e185b10c2e0b74008821d00b20a1415d80470cce06dc0038254801700345ca8b9316da2e642d881c3000a2e442878b9f0322393c2548e0b058236f42c482d900c214e40048591172e15cc710828f10a218947e78f3f173a3ca44fe865f0dd602fc5c782a9005216f400a832506460f047b482bb02ea05cc0e68629066e07d43f586b704121f447dd811f05e621cc326806316ca21b4069810100160d5200acb91001a2e642d882a90b7a0014014865f13fa124c28781c30c2e0b745b282e1057606d40e686290f0e07fc144858503e50046006852b000a04a42f4400b9e8e02e43d38807016900265c9800d16da2e64002800903222e7a004cb95003a15cc5c98b910d320034002850f1b7a2db45cc81c30b62393c7058f3f1a663bb45cf849300220c9419483231ed20aec0e68059098a2e7479489fd0cbe173c1de83b3098e1c1c3828b65171e35247dd8009012e1e1c31481c91c42) (q (ReplayFast.packedGroup 1 0x6073800d173e0014000819117250006000800d173e124c46e8009000615f41fe8007000a00345cf8003001e0ca41918b650576002a007cb9f1726) (ReplayFast.packedGroup 0 0x172a000c0008b6d1731000e00d8b928003003400085b101cd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800089008008000000040006000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800089008008000000040006000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800089008008000000040006000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 157, 158, 174, 207, 219, 228, 231, 235, 251] 0x800089008008000000040006000000000000040008000000010000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

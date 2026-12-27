import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x124818)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12fe5827a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x101dfc260)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x158880)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0xecdd23a2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1546a128e)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x117e2826c)) (leaf 0x1b23244c859)) (.fork (leaf 0x12621441803) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xe0dba372)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13ee764ea)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x10ce12266)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1f43d85b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xf75e725a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1706d929e)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x124e42274)) (leaf 0x1d639c71863)) (.fork (leaf 0x13a25449885) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(prev h 17 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 13 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 20 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdcdb224a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x108609264)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xf25dd3b8)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xc216428821) (leaf 0x161ebc296)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11ee36270)) (leaf 0x1fa3746685d)) (.fork (leaf 0x15a2744888d) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe75c7250)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x149e8c288)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1358ba)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xfbdf025c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x17e6f52a6)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12a64d276)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 12 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 25 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 18 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x12589a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e84c)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x105603262)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x2bf)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf05d9256)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x15aeae55a)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x15226444885) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe45c124e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1438d6)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x134838)) (leaf 0x1e234464851)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf95eb3d4)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1776e72a2)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x128649276)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 18 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 20 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdedb636a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x140850)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10a60d418)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1f21e43a869) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xf4de23c2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x168eca29a)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12163b272)) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe9dcc252)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14fe9828c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x114e2226a)) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xfe5f525e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1857032aa)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 13 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 19 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd8daa248)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x130e5a27a)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x103e00260)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x2b7)) (leaf 0x1c237c3085f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xeedd63aa)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1576a7290)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1378be)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3105209411821441004) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xe25bd24e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x10de14266)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf85e925a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x173ee02a0)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x126645274)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1aa2744c895) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 11 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(start h 3 (by decide))⟩,(cycle h [47, 48, 111, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12681c)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x136e6627e)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x10960b414)) (leaf 0x19a32462845)) (.fork (leaf 0xf21dc3a859) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf3de03be)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1656c3298)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11fe38270)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x129822)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14ce9228a)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x113e2026a)) (leaf 0x1be35c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x181efc2a8)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12be50278)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 19 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xdbdb024a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x133e6027c)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x106e06262)) (leaf 0x1822fc50841)) (.fork (leaf 0xf21dc2b837) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xf15db256)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x15e6b5294)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11d633270)) (leaf 0x1c23746689d)) (.fork (leaf 0x1922a44c889) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xe5dc4250)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x144858)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x110e1a268)) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xfadee25c)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x17aeee2a4)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x12964b276)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13225c49817) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 12 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 43 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xdfdb836e)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x13b66f280)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1338b6)) (leaf 0x1ce32463847)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf5de43c6)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x16ced229c)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12363f272)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12a824)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13683c)) (leaf 0x1c236464899)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1005f925e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x15787e)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x12de544a6)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 19 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 32 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 22 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd7da8248)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13065927a)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x102dfe260)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x2b3)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xeddd4254)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x1488e0)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x118e2a26c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x14a23444885) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12789e)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x142854)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x10d613266)) (leaf 0x1b632c4584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xf7de825a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x150870)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x125643274)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a2644a885) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 17 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 20 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xdd5b324a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13f84e)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x108e0a412)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x10c177) (leaf 0x1fe3ec5f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf35df258)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x14c868)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11f637270)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x19a2b446885) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe7dc8250)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1458da)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11361f26a)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xfc5f125c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1548f8)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13c848)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b817) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 12 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 19 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 15 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 21 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xdb5af24a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13365f27c)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x105e04262)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1b23244c889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf0dda256)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x14a864)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11c63126e)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13222442809) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1288a0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x145e84286)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10fe18268)) (leaf 0x1ae35469853)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12e8ac)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1528f4)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0xb214424845) (leaf 0x128e4a276)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744a885) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 24 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xdf5b736c)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13a66d280)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10ae0e41a)) (leaf 0x1ae32463847)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xf55e33c4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14e86c)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12263d272)) (leaf 0x1c237c50861)) (.fork (leaf 0x1a62cc4d893) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xeadce252)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11562326a)) (leaf 0x1f23646a899)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1887092ac)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x12d6534a4)) (leaf 0x1e23b45686d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 19 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xd9dac248)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13165b27a)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1318b2)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x2bb)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12b8a6)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x157ea8290)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11a62d26e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe35bf24e)) (leaf 0x15a29451825)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x142e7e284)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10e615266)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1f61f43d83b) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf8dea25a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x151872)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13b846)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a885) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 20 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xde5b524c)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x137e6827e)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x109e0c416)) (leaf 0x19231442845)) (.fork (leaf 0x1f21e43b859) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xf45e13c0)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14d86a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x139842)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x340580a012223044010) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xe8dca252)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x14685c)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11462126a)) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12f8ae)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1558fa)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12c6514a0)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22844c897) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 13 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 19 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 16 2 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0xdc5b124a)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13466127c)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x132834)) (leaf 0x400608be1702c050040)) (.fork (leaf 0xfe1dc33837) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf1ddc256)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x14b866)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x11de34466)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19226444809) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe65c5250)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x148e8a288)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x111e1c268)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xfb5ef25c)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1538f6)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x129e4c276)) (leaf 0x1f23c474869)) (.fork (leaf 0x13e2644b817) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(inc h 12 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xe05b9370)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x13be704de)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10c611266)) (leaf 0x19231c44849)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12d8aa)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14f8ee)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13a8c4)) (leaf 0x1d639471863)) (.fork (leaf 0x13225449885) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0xec5d1254)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x153ea028e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x116e2626c)) (leaf 0x1f236464899)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1308b0)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x18c7112ae)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x13d8ca)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x17627c4e89b) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 13 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(inc h 17 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd75a7248)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12fe584ae)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1025fd260)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x18ff182b0)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0xed5d3254)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1546a1540)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11862926c)) (leaf 0x1f23644c859)) (.fork (leaf 0x14621441803) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12781e)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13f6774ec)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x10ce12422)) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf75e73cc)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1706d95b0)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x124e42482)) (leaf 0x1ce38c51863)) (.fork (leaf 0x16a2744a893) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 11 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 17 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 20 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdcdb2362)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x134e624c2)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x108e0a264)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12c8a8)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1626bd296)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11ee3646a)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a27446885) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe75c738c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14585a)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112e1e26a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xfbdf03de)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x154878)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12a64d498)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b817) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 12 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 25 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 28 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 21 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xdadae24a)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e8cc)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x105603404)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x63e)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf05d93b0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x15b6af55c)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444885) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x128820)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x145683286)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10f617268)) (leaf 0x1e238468851)) (.fork (leaf 0x10317b) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12e82c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x152874)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x128649490)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a885) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 12 2 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 24 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(finish h)⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 18 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 27 2 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xdf5b724c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1408d0)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10ae0e264)) (leaf 0x19e32463847)) (.fork (leaf 0x1f21e43a859) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xf55e3258)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1696cb29a)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x121e3c272)) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x1a626c49883) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xea5cd252)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x15069928c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x114e22442)) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1568fc)) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12d653278)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 16 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd95ab248)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x130e5a4b2)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x131832)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x2b9)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12b826)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1576a754c)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x119e2c26e)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3105209411021441004) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xe2dbe24e)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x14267d284)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10de14426)) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xf85e93d0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x173ee05be)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x126e46274)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a2644a815) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 11 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 20 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x12689c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13766727e)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x109e0c264)) (leaf 0x1aa32462885)) (.fork (leaf 0x1f21e43b875) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf45e1258)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x165ec4298)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11fe3846e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x15a2744680d) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1298a2)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x14d69328a)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x113e2043e)) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12f82e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15587a)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12c651278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b22644b895) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xdbdb035e)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x133e604be)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x107607262)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf15db3b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x15eeb6294)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x11de34270)) (leaf 0x1ba3546689d)) (.fork (leaf 0x15226444809) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe5dc4386)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1448d8)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x11161b268)) (leaf 0x1b635c69853)) (.fork (leaf 0x1fa1f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xfadee3da)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x153876)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12964b494)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16e27c4c897) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 18 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 15 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 21 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe05b924c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13be70280)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10be10266)) (leaf 0x19231c43847)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12d82a)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14f86e)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13a844)) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a893) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12a8a4)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x15369f28e)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11662526c)) (leaf 0x1f23846c899)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x130830)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1578fe)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x13d84a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 39 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 26 2 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd85a9248)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1306594b0)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1035ff260)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x2b5)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xee5d5254)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x156ea6290)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x13783e)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3105209411822042804) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xe1dbc24e)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1428d4)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10d613424)) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf7de83ce)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1736df2a0)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x125e44274)) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 11 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 17 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 14 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 20 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xdd5b3364)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13f8ce)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10960b264)) (leaf 0x19a32462885)) (.fork (leaf 0xf21dc3a869) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf3de0258)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14c8e8)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11f63746c)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x15a2344280d) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xe7dc838e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14c69128a)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11361f43c)) (leaf 0x1b235c69897)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xfc5f13e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1816fb2a8)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13c8c8)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b895) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 12 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xdb5af35c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13365f4bc)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x106605262)) (leaf 0x1101bf)) (.fork (leaf 0xf21dc33837) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf0dda3b2)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x14a8e4)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1388c0)) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226448889) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0xe55c3250)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x146685286)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x110619268)) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xfa5ed25c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x17a6ed2a4)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x128e4a492)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e2644b893) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 12 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 18 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(inc h 15 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 21 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xdfdb824c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13ae6e280)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x133836)) (leaf 0x1ce32463887)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf5de4258)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x16c6d129c)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x122e3e272)) (leaf 0x2023846e861)) (.fork (leaf 0x1a62cc49883) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xeb5cf252)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x115623444)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xffdf825e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x188f0a2ac)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12de54278)) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 16 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x12581a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13165b4b4)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x104e02262)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x2bd)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xefdd8256)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x157ea854e)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x12e23c44887) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe3dc024e)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x143856)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x10e615428)) (leaf 0x1e234464891)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf8dea3d2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x176ee62a2)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x13b8c6)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225442815) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 24 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 18 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 20 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xdedb624c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13866927e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10a60d264)) (leaf 0x19a31442845)) (.fork (leaf 0xf21d434859) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xf4de2258)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14d8ea)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x120e3a272)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1a626c4b893) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe95cb252)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1468dc)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114621440)) (leaf 0x1b235c64899)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfddf425e)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x184f022aa)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12ce52278)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b22844c895) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 16 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 22 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0xdc5b1360)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1346614c0)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1328b4)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1dc2b837) (leaf 0x2023c4608b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf1ddc3b6)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xc217428821) (leaf 0x14b8e6)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11e635270)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe6dc6250)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14968b288)) (leaf 0x2023f46e87d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13583a)) (leaf 0x1b634c49853)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xfb5ef3dc)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x17def42a6)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x129e4c496)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16e2644b887) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(prev h 12 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 18 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 21 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xe0dba24c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13e6754e8)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10c611420)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xf6de625a)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x16fed829e)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x124641274)) (leaf 0x1ca38c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xecdd2254)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x153ea053e)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1f236464859)) (.fork (leaf 0x14624c42883) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1015fb260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x18c711620)) (leaf 0xc21742884d))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x12f65727a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1762744d893) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 13 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 26 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 20 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 54 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 17 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 23 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185c31d4c6d8d6a189431e4c6b835a1a925b4c2a716d20aaa634c6ad04c607ac1044c678d5606dc10b81d898cb1aac2a485530d5a06dc0ec4c6398560bc418482ba98c317c434e4c5b944a307c5134c4b91d630744764c51989a208c6288c4a989b31246268c5a98a3313462887fa9893317c62487da989b312462687de98bf1f4c3ea8c5d98ba1a6c1e5869898bb01dc34b83cf0d31316e3fb8801101131266248c430f9531266248b1f0f7531266228c490f55311662c8c450f3131663c8879318ab315434d83ab0d3931560298697074e1a72629cb1b18a621da58dc869184621aa629cc5318a23134432885510022c6c40587f90ff61fac3ee87d507ce1a6258dcc1b18a631146248b1f189a310c432880110ce213c62b883b10422c6c3cc87ab18aa1eec3e587de98af215442988290dda20aa62acc4518922c7c621885510a62084411880f102220243fb8b1b0f321eac3dd87cb0fb61f4c3ea809d081e1a6a58dc811101e215442987910f26027c208869a98a7306c62988509837210c60d884498a7314c6268c51107e2104414882b16361f743fd8c4b1042313e40786eb1021312e400880a963720ac41487d30dd21f52628cc4d18a21f8a626cc4d18861f32626cc4d163e1ef2626cc49189a1eb2629cc4518a531266228c490f3531166228c170f0d31166228c4718821dc43b987690ed61d6c3a387410d9e1d0a629cc53189231346288c43163e209c400880b104a2044407879b0f5a1ef43e687e30ff61f743ef87d30faa1f2c3dd87ab0f321e443c980a3082a1a6a628cc5118861f3a628cc51163e1efa628cc4d18a21eba626cc49189a1e7a624cc49182e1e22624cc4518921dda622cc47188a1d72623c755182a1d5a629cc5310022032629cc53189a31446218b1f182e31143fe87ff0fd21fac62387890f3e1ebc3df87cf0fc21f8c3ea87cd0f7a1eb43cd878716361d743b8876b07d21a6258dc75516361d5a623cc49188a1dd43bb876b0eba2ee43ab4c5398a6310c58f8c51189a305c6248c4518821f943f387d30f9e1efc3d7879d0f3e1e443c487750eee1da43af801b0e821d1a626cc17189a1e2a60bc77f182e1e02629cc4318a61f42621c7c318421f12629cb1f18a61f0258fc7b318321ed2629cc5118a61ec2628cc51189a1e843d187910f161dfc58f878098a7314c62887a498a7314c621878e98a7314c623877c98a7314c625876698a7314c627875298a72c44587873e98a3310c626878c9887311c621877a988f312c62387649897313c6258750989f2c3c586873c989b310c62487789887311c6218762988f312c623874e98972c34585873a9893310c62287609887311c621874c988f2c2c5848738988b310c620874a98872c24583873698832c1c5828734987b30f45684c3f959e30f63588acc986330c44dc4c3b986226da61ccc31136930de61889b2986b30c44d84c33935e30c635389ac985f0024387800a985b0024386800a98570024385800a985300143838006984f00143828006984b0014381800698470024377800a984300143738006983f00043718002983b000437080029837000436f80029833000436e8002982f000436d8002982b000436b800298271acc35486c498231ac435386c2981f1aa435986c0981b1a9c35886be9817178c0054c098bc2002a603c5cd001530162e5800a980717240054c018b8e002a5ffc5c500152ff600585c300112fee00585c100112fe600585bf00112fde00585bd00112fd600585bb00112fce2c7800697e316340034bef8b16001a5f6c589000d2fae2c3800697d316140034be78ad6001a5f2c569000d2f8e2b3800697c315940034bdf8ac2001a5eec0070abe00125edc0070aba00125ecc0070ab600125ebc0070ab200125eac0070aae00125e9c0070aaa00125e8c44500152f3e221800a979b11040054bcb887e002a5e4c43d00152f1e21d800a978b10a40014bc3876e001a5e0c3b5000d2efe1d98006977b0ec40034bbb875e001a5dcc38f00052ede1768008976b0bac0044bb385d200225d8c2e700112ebe1728008975b0b8c0044bab85c200225d4c2df00112e9e16e8008974b0b6c0044ba3859600225d0c2c900112e7e1638008973b0b140044b9b858600225ccc2c100112e5e15f8008972b0af40044b93857200225c8c2b700112e3e00482b500152e3600482b300152e2e12f8004971309740024b8784b600125c2c25900092e0e12b8004970309540024b7f84a600125bec25100092dee120800496f308fc0024b77847a00125bac23b00092dce11c800496e308dc0024b6f846a00125b6c23300092dae118800496d308bc0024b67845600125b2c22900092d8e113800496c308940024b5f844600125aec0050442001a5adc005043e001a5acc005043a001a5abc0050436001a5aac20f00012d4e106800096a3082c0004b4f824a00025a6c12300012d2e0908000969303240044b47818e00225a2c0c500112d0e0618008968302d40004b3f8166000259ec0b100012cee0358004967301a40024b3780ce001259ac06500092cce0318004966301840024b2f80be0012596c05d00092cae02d8004965301640004b2780ae0002592c00100aa000a591c04900012c860238000963f01140004b1d8086000258dc03100012c660178000962f00b40004b158056) (q (ReplayFast.packedGroup 6 0x2232729c6d10151394613686b69c9f0e1c34b4e4d830a06040c386b90d42392e3128e3e9c931ae46e28e3e9c8f093435a4e4583b61b346674e438bba0b6435a4e41982e316271fc6770d7138f612682a69c7726ec29789bc9c7327344e781c9039e1aea71bc12b191538ce34d8e0b1c6538d634d82491c4e38ce606806f015538c65b78db29c5f1a8c09a808b02fd38b609a817e9c5701bc03c8e109c530f5c1f08c0e9c4f090c1248e0a9c4b19e435c4e238d7219cc39186789c4319cc35c4e1f8d3601bc04680aa9bef0fcc34c4dff9bfe37da70ec42f0d35386e33286b69c331ab410286d30411385e28085050d4604ac3504e1580f601c47084e13893a12640d74e1184fa0a0c6064e0f82aa1a7a6bac4571ae9383666683311a29322664482710155382e045808f1819382635a857b19fe1902703c0ef01c63042702c5f10bea380e1b086b69c031a7c09581549bff065c28186a29bfb0fc4672839d0d5537ee21782711b2d37e60ca81990d4a37de28386a09beb1ad433e86230c8937ce2b78573181d37c635280b9035137be04b8d3f181937b628585050d42038c6f5c13b1a8d2c763568201163a08226f4c0e901da1aea6f3c5010a3d379634b838d0e220e226e2cdc50c661a826f1c71d0c29378634d8051014d377e350813f02cd37763578d8f0c2a17446edc5e71825376610086ac98f331e434f4dd7884e1a6a6eac699073215f41f84dd3968e30426bbcd770d4137466e7834f0d71373e32586550d6e0d343514dcd8d6a176c67f86429b97080c3564dc99b8a0c4c6e3c6430d69371667f831b0d69370e1fd86989b830bfc19c4b7f96c62dfc5968c0c9b7f1a846d984b1027e1a8a6dec6b50afe36626ddc63b0d6936e61418ce29b6f363c6bc8cec9b6b152c3564db382ca1a826d8c5050a021a84351813f02c936be19b86b49b5b1a845978b2b02c936ae25284ab1b5305ec3514d139a261ada6d3c0511b4b35cc3564da3893214926d0c6b90cfe189428286769b3f09c41af4ccd8606333435a4d9d8d5a085c6cdc1b70401366635a85d90c75365e052869a9b2b113c25684ce9b2707643554d918d36108c38b84269b1f17f42fc8c129b1b0c0418184c29b17058c3504d898c0e18246094d8787fa100c35e4d85873e0e8435e4d838d4a1a546c0c4990a35343e6878495035135fe35b83431afb0d9438083629af706140d64d798bfe17ec6094d77894a1a8a6bac3d3098535ce2f9869c9ae3052c30e84c29a9b1adc1338d4c9adf05843504c6d8d6a19f46364d6d8d2e1b4c6b44d6b86ce1ada6b4c0250d2d35766ae8a529ab7356c5504d679aba29526b2cd5d14ad358e6ad8aa29ac31a6c2c88d5f880e10826aeca4f184e29426adca9d185a2a7a6acc6b706960d8a68bc47d1a2d34966928a669aaf34945344d559a4a29aa6a9ca77051a29e26a8c26b0459353e0a7869e9a9b0d041b04d4b98560aea6a4c4f70d45351e0b486a09a8b16942d186b704f21ab2605c69d091e302c68b4d438d3e0c040a74d4183c21aaa69fc40901361a8a69ec6a5085e146a69dc6170c3a34e61af86b69a6f1a2433f86b70d7234d61a183609a67077c3554d318d3a123c60585f7182534be0ee86aa9a5b176c2ee81129a57334431d8c050bae304a694c6a50cfe14142904d2786c61ada692ca6318522992691c3051a43187c34f4bad86ea2eb41bc4c098c821ad2603c615180e30246094d1f99de052c2614d1d8b26166c6074d1b819e038c08b4be597ce0f845f286a1031a346633a86b89a2f11dc6094d158c7e1cb431d4d1385fe0d7a5f8c6b90ce22fc433b4d11973e3042687c4a10d5d34362eb86ae9a1718543574d09817610cc34d4d07855a1bfc1544d058b4e303a681c6a10aea15c460784a907ae13a2680c181032e321a67fc62f0c4e1a8419086b899fb0d0c1b14cfb854e33e6138826d0d360ea43564cf788b611246094cf588aa111c6094cf38c021aba678c3450caa1ae2677c45d0d3933b61bd86b899d730b46084ce9849609146064ce782a61a7a672c6990076010434b83cd07e1338e1bc86b899c30b6419b4cdf8bea1a7266ec3cd0985336e35080ef02cd33663528c890a35335e05c80bd19ab146c3524cd38d2202e43524cd18d6a1904394863e999f078c3554ccd8c3a0c3434f4ccb96062c4a62dcc5b145d332662d8a2c998f316c5154cc598b628a2625cc4b11f1330e62588f69983312c47a4cbf989623ca65ecc4b11e132ee62588ee98a7314c4444b1b963621d265ccb1b10e532de58d8870996b2c6c4374cb3963621b260dcc1b109d32c660d884c995f306c4254cad98362122655cc1b108d3146628883c9953314441d4c4d989a207a653cc4d1039312662487f4994b31243f94c5f98be1f62651cc5f0fad310e62187c89943310c3e34b1f963e1ee264fcb1f0f6d311662287a898b331643cb4c9d98b21e5260bcc170f09326e60b8782988f311c3ad4c99988e1d62620cc410e91325e6208746992b2c143994c938d6612e2648c6b106a1323e3588322991b1a9c0e14c8b82ae1a7a644c4390d31321e29086a4990b00a434b4c83894a31fc640c3130d4131fe25284b118fb059c3504c7b8d3e31e622884c298ef1a7c0c681850d421a8c25284c898eb1ae435b8363052a0de2639c18102cd31c662e807307e20e4c34b4c6f8d6a) (ReplayFast.packedGroup 6 0x3c2c7824f1d9e3a3c6278fcf1f1d493c5e78b89631e353c8649d8f209897312c7794cc399863c4a660ccc11e2932fe65f8f26997b32f47944ea79d4e235c65d4cb390ae32ca655c82d195531166228c5e993f327c6514c45988a310a64fcc9f194131166228b1e993f327c3d38c9d0eda326a64ccc99192a1d126e8cdd11a453b461278ed10d553eee30c8fb9999a1ada7dbcaff1602332a72fc2851cbd38d61218e349bf710e46fd4c8999121a6a6fecdfd0d31301e60386ae9a5734ac35a4e57984a395a7dac3c70d313ece74b869e9f6317c434e4d9f9b3e1ada6f3cde70d4938367218e0c9b6337fc6d84d51984a3542670cce10d6931962a68c649f5f317403f4fad98ba01f26e2c3350d69373e6e78dc49bc7378c3574fab9af61a926b6cd6d19092eb65d686b89f5330a41304c1f983e08427d3cc1500653e960bf86a29f4705e43514fa19846032a7cfc15f0d413e761ba86b89f3713ec3514f998a3e1a9260ecc1d09213e5e29186a49f2b14743524f9389e61a8a7c8c4f50d453e3e0ed86aa9f1b0cd435a4f8b8cde1ae27c4c4230d353e1e01386969f0b008c34b4f8389ca1a827c0c63d0d693dfe32286b49efb13e43514f7b898e1a7a7bcc4eb0d413dde27386a09eeb132c34f4f7389921a7a7b8c41f0d353dbe61083b89edb30b42e74f6b86ee1ae2647ccff191d3da61c486969ecf06ac3524f65835e1a927b1c33b0d69345668a86b49ec318fc35a4f5f83521a927aec1ad0d493d6e1b286b69eb3123c34e4f5788421a6a7aac41d0d353d4e212869a9ea30e3434b4f4f81521a6a7a6c3f10d313d2e1fc86989e93131434f4f4789861a7a7a2c0ab0d353d0e056869a9e8308143564f3f84121ab279ec2070d593cee053869a9e730fdc34c4f3780421a5a60ccc1907593cd629f86aa979b04c425b86a097971a8c5e58bcd09f13cce1ca86989e631ad430d85d71b8d33c66e88cf10d453cbe61285629e5b2df45c08e189cf31ad41898ed499ff33fc73c4ec7883a375c5ef8bef1d8d31ee34f83c718f53cae2528dbe988f311c3b74ea79d4e23fa794cea712013c9e75389029e4b25444aa4f2392a2255a790c95112a53c7e4bc897c9e3b25e44bf4f1b92f225ea752cea513193c66752898e9e2f3a944c54ea39d462922750cea114e13a7e74f8a989d3b3a745544e9b9d362ac274cce9915ad39c67388ade9cdf39bc5774f159d4e2412789cea7120d3c464a889589e1f25444ad4f0d92a22572785c97913013c264bc89829e0f25e44c24f059d4a2642781cea513253c067518a4a9dff3a8c5264efd9d4229ca77dcea114e93be674f8a9a9def3a745554ef59d362aca779cea712113bc675289949ddf39bc5784b1b9636221a776ce9915b13bae7388ae098a7314c4504ee9890211e46094ee7819a03546084ee58a4a147c25181b099ff0c5467f86b49dc71ad42bd86409dc30bd417b8c109dbf382c0bd4edd999a0c0431d4edb8d3e053c6a18ccd0c753b662f886ae9daf1a7c03c8ce69dab0ce435a4ed388c6113c6094e439c861aba768c5810d313b3e3128dc69d9b1a742f886ae9d9716547144ec98c4a1ae26bacd750d3d31ce63986a09d8f2f046074ec5830206ba761cb7118193b06228869c9d7f1ae475ec3430d453a1634f84a91d0937166e2836f0cf13aee1b686b91d56392275ccbbb177a352275bc06f18193ad625284cc9d6706dc3564eb187fe101c6074eaf87161a5a756cc5507460ea46ce86969d57063c28986a09d531ad416b8334995312743574c5183ca07b435d4c9786820de2620c4cd0d3d315e34b80210d8e009a60bc69b1c3e02ac62cc0931819306e400880698a7314c58dcb1b1836312462f8c43163e311462c8c17188e1dbc3b58c570d2e00f43b44c579836312462f8c43163e311462c8c17188e1dbc3b58699072a1da260dcc1b189a20044034c1b9836218c658886118ae20da623cc4718823254398872f192e1d0436487429837306c6288ca71022203c65488290dd620aa753c6af0d3a23f424e88fa9d4b3a943518ea70d4a26240c389869d4b3a9435c89890a22261a753c9891bfe261a752c9891bf2261a751ca45184a291a750cea10d3629bc1398a6c9d4329bc6a28a6c9d3f2a546158a969d3b2a9c3578e4315493a6e5568c2f155d39be73786a31d361adc5768cf115d53a6e5758aed1cde348e32786a29cdf2bb46e88aea9d332b4c74c86b51cde1adc6918ad49d332b4c56a8e6f0c321ada738cadb15ba39c473ccdc50d7139c67388e790d693a5e09581529cff333473f4e958d3602a405286e5054e0aac5b48b61170a3032749ccff0c4a338a748c0f301d61aea747c9bb0a5226f2745c9cd139e14ec29986bc9a1f343c7454e8d8c4a3022745c4950d493a2670381109d0f1a845ba8b7302bd3a161df84c89d0713a43504e8187260fd273fc66106bd39f66148c0e9cf712ac09f86a09cf32b6c18a8adc9cef133434f4e7595f62bf2739c313067539c656d8cff15b939be5698ccd15a939b60be86a29cd72ce46064e6987ea1a62733c0e501c21aea732c0e701ea30426dac2191b69398e71e824f1b75397e34f827f1cc201e472f4e618d3e053c645830b025e303272fc06f1c56303413f8e209cbb01bc0558b3902a1392e72586b89cb71fa41f187ea9cb30dc435c4e5780f608b272ac88b08ca))) (q (ReplayFast.packedGroup 6 0x37927ffcabd0c022aea729cf33072634ba6f2cde51ea23ccc6c94cef8e4e342a615cc0d19d20a141564ff78d5e3fdc61582d305fa33bc34e84590d2e17cc35682f1037e352a615cff7185610bc34d86af0d3a116422486971ca601442f986ac9ca712647294c89855a1be41554ff58aea303a729ce5317161ad43488437085e1a6c13884391bf63a5459680751f9e36d47fa86ab0bb215f46038f809ca710bc34d82710872394c6444e918d06321a626cc4d03393fde21c842f0d3609c47fb8d970d5e1a7422c869700a217cc3564fd38d5615f435585270bb20e4c7e94e679cce3a446084ffd8a6e14c435e4ffb8c563d827fcc47d18253f763518cf11d7e3f727cfc5ad181d3fde34e8ff709321aba7fbc42f0d361a7422c8697086e09c421c86d11e9e2e2c7e7807500da116c2248cf11fee33a47e682ad0d720a1435786831b1e3e7c7104ff7885e1a6c34e84590d2e10dc13884390da23d3c5c58fcf00ea01b422d84490d6a3fd4355857d0d5e1a442ec8f811d2a36d46034f9f9fc63afc28086a10d46381c68081771d0e0ab45b68b6f1f3d3fd634d827104861abc3488fed0d7237746da82a69fe72e0c6064ff185120a3c35d4fef93fa15044fd4fe793be276c6918fe69fdb38441564feb8ba218846e34fe98ba218843234fe793e627bc5048a051e263bcc51c8a371f7e328c5448f289fcb0c646d74ebf89fa141475f4fe3867e0d247f0c6b90a021a8a7efc50909fe3afa7eec4a51ef93f6e5ce8c109fb3381c08a4fd786861ae46c78e3e9fab00ec34b4fd38a8e3cd27e8c3430d713cce01e8f330d2d3f3e036807518193f367088ce905593f2e4f48a029f9327a44ff4f2193822742619c9c113ad35966b28c329e2f3c5c6194f2392463c8a77ecefd1e413a664918f209d4f3a9c4884e9b9d36230265ac8a711813a7674d88c69df7229c4634c9f90fe2242659c87f112d39c67388cb2995732ac6594ea59d4a327c781cf031acb3594750cea11dfb3bf477d8e9d1def3bdc74dce9b1deb3bd465a8e711d3132262178c889ce3306c7384ec59d8a1a92622c5f10d6d311e6238c44994b311c6524c49988e31227e0cc471f813a966238ea4993f311c64f4f03988e3c0a6b2cc471ac93a866238ea09dfb311c77e4efb988e3bea74ecc471d393bde6238ef69d37311c74d4ef5988e3bd265acc4719693a666238e989ce3311c7384e41988e390260dcc4718353f1e32c84ba9f8b067c1924fc385f60712626c35506a531266248c4c9f83312440c4ca5994a3f02720ce411029311662288149f83311440d4c1b988a306a777ceef15ed30f65608c3c99772b0c65d4c43958232ea77ccef915713ca67948ab89dff3bfc6214f279e4e310a7dfceff15013ef67938a8098b7283c62d4f15941e3c52691ca0d1e2932564f189f6993727844fb4f0793c627e2618cc3113953c6678c89ca9e1b3c347834ef19e1a3bc2692cd251de1327648d89329ddb246c49a4c4b91a2312a629cc53117132c662988b6994f329c6584c4d989a3bb2720ce41100931166228804963f2be457e4c998e823262650c74319313bae3a08eea98bf1d0c7754e9f9d3e2ada780cf0118bd310e7808a8299473c0453e4ea39d4629ea62fcea314fd311662287ee989331146244e41988a3902777cae91ddd39be5738e6e987b2b2c61e4cbb959230f261fcac7187d3be65478ef89e532a3477c4eff947a3bfa793ca3b1dfd316e5118c5a9e2b288462d4cc9943e3322789ca1d1991331e50d8cc69de728646634cc5942e331278dca1519893a9675289d2993f327c4e14ea5993e26fa618c9ab18613c664d48c309877269c61d4f05934a30ea61cc9a3187130d64d08c38986f267c61b4f039e0630d2619c99b1869327e64f8c329e07327c4ce4f0792ee3c1a778c9751e0d3c264b98f089abb25c47844f0b92de3c2a6b3c96d1e153c764b58f1c9e3f25a478e4d659aca3c7a78bc9651e3d327e64f8f169acb327c4b34f0d929e3c32692c94d1e193c3e4a58f0e9aaf25247874f11928e3c426aac9451e213c8e4a18f229e4b25047914ea19d423c92790c93d1e49327e64f8f209d4324fc64fcc9f12413bf64928c9f993e243a77dcc9f1225312e4748c4a9987239c6614d5b91ca330a660c8e31981358e4708cc0997f237c65f4cbd91ba32fa74ece9d19793a9e46c8cbc993f327c7534e9d91b6327e64f88be9def230c64fcc9f11493a6e4548c9f993e223a77ac893193f327c43e4cb5993e220265cc85f197132de42e8cb69d333a6465a4cb390b232d264fcc9f19653a6664f885a996320e46584eed906e32c2657c835195d32b64198cae9ce339c46564cab905e32b264fcc9f195539c64188c9f993e204a60dcc9f102d31266248c1a994b329460d4c9f9006327c3f64e41993e1fc2623cc471c81332e5808cca99331cbc64c4eeb8e62326261ecc3d1dd530fe61f8e70987b30f47764c3f987e3a6277ccef91de93a7e74f8e9a9df33be477b4e9f9d3e3a7277ccef91ac53a7e74f8d5a9df32a4c77c4e9f95223a7a77fceff1df53c067808efc9d473a8c7504eff9dfe3552780cf011aad3a8e7518d249dff3bfc5304f019e02297a751cea314b93bfe77f8d649e033c046b34ea39d46357277fca431dfd3c065208f009d4728fc7514c33933230ca783cf071de13c267848f029e17) (q (ReplayFast.packedGroup 6 0x90c158828116ea362c0768e0720ca2ecc7a04f3f8d5a085c6f282b11e7e075c08950a997fa1ab410b905f181542e685c8b8b2151432e3f48fed0fd53f6e35b8cf11eb52ebe5d78fdaa193430c3564d9b9b361ab2863c9bb037626f276fcedf0d4543167f68df6a0c31a7460590611eb1366e0288d9aa1871adc13b8d38a183047435150bf9766386285ec4fd0a49417e62a8d971b36417a85dc3331b7542e61a58c0b0d45352e06a82d51a9542de65a8ea6a16b2cc46d950b387360e44858c697036e3cda857cdcb0dea3d027d8c6af19be3ec435b90af060242aa857c6990d6a1abc7d886b719be42bc7af81b11d5642ac76e861304e2380c69b8524a1571adc1388d38a15f42bc7d890aaa15f1ad42bd85830afa1aac85686ad0be61a72856c21704de0a9a855c6b70602367a5e1cf7f0cd2378a801d0030d712efe5df8bc31a9142a662a80aea14b429435150a78be21a72852cd171ef9337e66f86aea1473b9c850cb9b18f93aee6788eba980709dc3564eab9bf23aaa5ffcbff1805427e18b8c7ca13b12bc7b9507f85a641fa84dc0d11915426634d83a307a63d52808c2cd202133ce55e8cf315753efe4ef89f314123c4c78a8a391f7e3f9c79489c5151230dc6518f1f146e3c947798927140a24544f78cbd13b223144e789cd0a72408a84bc9cf0dee273284ac9bb038226f2849c6a5212306347ae508f83023d72846c8110812203a81dcf1f118a40ec792508b922a249a81dd03b124d422653b8a7905260a44606508793fa1bf44fd4e3f8d72304c6c786311c7d3bae77583811931421634f80d31a9d420e4dd852d137942064fe89fb03ea07a435d507f859e3042802d0050d4541f64e781cb139941ee7758383193141e620d8d96a0ef33ac774507593fa07cc4fd506b881641aa839c69d0be21aba838cd450b421a6c13786aca0df18946e3506d97a2304a835cdef0802309c60750698ba218ac6e350678ba2345a832c04d009e1aea831ca770b5629e2830cee90d4604ac7364ba997523cf282ed05d1ead417e1d18696a0bb12247c9505b9a2e12cc7be50599bde36a282bc6211efd3aae75586b8a08f11a48234e1b9c361ada82ac9fd03de27ea829c3c107aa303a828cb731b65413e35c8d491f222f3c801504d911a3994445504b93b627bc5058f1314723efc7948a89194628dc7798a05140e27f44fd89eb03de275460689cf03a22732824ca7714f209fc1428c0ca08f119c6094e1b8c92386a822c13102563e4a821c13102563522770cabd1dc22aea820c69b181e3ac41e08dd6a07f3ac43518c0f025610046d4503d88161004607503b997a245281ccc431ddd40de4dd81b9137940d66fc8f5ca06731fc6ef86a2a063065c6ef4b3f8d36382c7a24d4b836a352a58bcc731b662c5c59f86baa05f12142418c129807300c6dd4e459c8a1aaa816c69b07460f147aa502b96ee3e3a5b5cd3316d6364a814c6ab07460ea434b86ad204f00ec6334e5f8bb6397a6d8cdbf1b6240966fc86b8a04722f477488ba9d131b2c06c8e88a0431a7c350834b0256380464583090616381c6a38c7d16562dec606501f834e335280ec69b1d62375a71ac69b1d6236427fcc7691e661daa743c90b1cf624326bccabd1af22aea72fce430bb2043c67286aa9c672234078888a99230a1c10a82ae9a0b16a46824da19e723fb60438085181939764088091101d40664e781cd1399366e6cd86ac9a6f34dc357869d085e406434f83010d3609c46b990170d5940663578d370d3e10dc217869b04e210e435a869120321a7424c80d71cba3334184830b20121aac6448fed0d723684648869700e6365c02885f30d59368635c869f0d3609c46788da10d4238cc72f8e209c671a845c18fe30a02385c70386a31c6634047434fed8d3e1a6c1388e111c563d1459c8c8a9cbb34dc34f901901ae1abc34e84990d6a1a4421b842f0d3609c421c8cf11cba353c03980790d2e112c22f8fed0d72363c6d086a11c021a8c7078501179a38fc7be86211ff13fb635a8e111fda0aac6448ed11b6a1aac2ec8e34a0371ae435a86910c4a36843078dc69c6b301c7c04e9597922f1c7be4c918896117c6c74c4d989a324280cc6af0d6a1a4469b869f086e10bc34d827108721a7424c8d730d5a406466690090d56322410b8b83054e3a547688e631c6a315460285d71fed4066357842f0d3609c46b986ad202f17c41798d3898db176463650159c0e35ba757c6971d5e1c4c7a84da7868e381a72ec69f1cba1a6a809c5e90d393fde60586a29a6f34dc66f86ae9a6f34dc7fb842f0d3609c4357869d20261a5c6d38dfb18ba36342f88d38a0271a743578d371fee10bc34d8271079a36342f88d38a0230c5c6d7500f96563032806c5e51825401e53b8f9f14f1362655e8d89157534de69b90070d5d402e70386a0a00b304c25684771ef934de35a86af0d2210dc217869b04e234ec80486ab1a6e1a8c7fb84391ae61ab410b82a71d2a3b447318c55180a175c6054c059b76301460450039826363c801500789321a7269bc437085e1a6c13886b51a7634dc1a58ff708721a7435790090d56401c34b8da72009401e1e690071e8d402635a857d1b31401e3578e35054e085c2f986aca00b37ec62e80731e8d400e3108e3e9f3f16bc7cf500196f6351a6f2c2d505a230427b4cf690a5e) (ReplayFast.packedGroup 6 0x3fcc35a514192162f344865015a02a1a8289fccff065a302289ec9e5212e3c8289dc2870d7542d659c90b4a27328dc77f4c59811a316289bccc91dfe28dc89acef3198e421c5004ceb823a33aa7b4c44b06fe3da2899c6230ae23022898c28504fe3e7c6108c0ca25f1a8c3248f7ca25b0fb47414cdd88b23372828cb7520a136063488d80a25710bc1e28f4ca04f409c35551298d3610bc8165127966230325dcc69907923ce45dc8f4ca0071ae433e9002a09f413c33e86b8973f2e8c5cf8ceca24b15ec34c51238be21aba890ca8b1aa63a8a72bc1bd1cad447e06080b9205942de408880f211a37bc3514ceba04644046754f1d9e3e3c744b08e99222a42da69fc8111a7e203a88eca8722373a7c55f50e98d2e328400b8c5e996f32dc874505ba0b61a8a88ccb3b1f09445e0e08696a22b22f423f88baa20f27bc74589d89dff28e477f8ca3220d428e85189cea2270f246075111806e00347c3505ba0b6304a887c5f10d5d428e29c89cc988312b46204d11819a03545d88d11214544362be8698a21704b463e50378d3e11641e98f46a12b425481b8696a21301c4606510795123ca2882c88d208e222a881c69f08b20f4c7a450fd8d3e43f46094e879216243474384b10d45440645e88bb21ff11fc08f86a2a1fb33dc2568f749eef1a8c316862b1d62345c70f4f798d423de43918f769cd31a646fb871b1cd143ee5448cbb150e3a7a87ccb3518f943de4e7853513993aa61268ea89cfb0f6473e50f58d6a09141888daea1e71a4435750f187fe101c6f950ef84de365a73ec3e51cfa3fb26dacdb50d5d43b68428696a1d713f428086a106261ae265ccf551776375a625cd1d1ead414e5a18d109ac3358434d90532082165c7aa4ea5861635427fcce43066236ea7f3c6b7067e0bbc6b550cd8aa215341534e4d9c9a43347f34fbfa19a39347df504ba19a39348254f01a19a3c02841d0831ff23a92781d0831ff23c0a750d0831ff23a8277bcff921063bda77ad0831ff23bd2658ccb11895311e7fc8c46994b3fe46524e419ff2390260dcff918353a767fc90831d3932ce8418cb29ce33fe47384c49989232e27e0cff91f813c9e8668f269dff433477f4ef99c9a3be264fd083193d3ca67268f289d3f393474f4fbda19a3ef2651d0cd19453a8e8668ea29d373fe48418e9a9dfb420c7fc8efc9acb3fe48418d64a1d3420c44150e7a106221258dcb1b113d396634786910cfa0ab472c8f5c97772eec5f78c0ea1cb3eec18286b4a1c737e435c85050a021a8468086a2a1c317c435750df8d420c5c5cf8c7ca1bb0f1c7b950db8a2214047b350d98d363ac47c44f35842e36d479a4c4d8d6a15c43168cd09c5f38bc35b4b4196822e0c626819aa1af11ec23a86bca1ab014413b8d96980731541d28c031b2d434e67f862519d93cfe3248fdaa0cb0d041b44d119762344283cc3d308ae133a75dc699078a3aea70fc6a31f221c847c94ebb87223d32653c9fd0a8627ea627cf1b198a3f268438fc898a73ab434e4bcd826e2f343514cb1963632c44518c5311161bc44464c499ff231244158829189e329a843ca11210e284a866ca591da2296a726ccdf15692c6e58d9083a1061a5c43d80db10f1420e34e887b08c221e2629c89d18a5329e7e08ca6a06f40dc84186aaa15311342248c8a9d2b1ad434e86af0be21adc2f986ad19be17b42f38eab2186432434c8e950d4242a430585d11c9a304c3518d1709663df274ac69d0d5e17c435b85f30d5a337c861830b06123a5413d8e0521923aac35a85ed0bce1c740c681890316060480186a317fa308c68b90cd0c16176c2ec8e4b1d761aac7be904f0262106470f907902924192866c6990d3a1abc2f986ad19be17c48618e950d6e09ec73f90cd0d6941968328c0d068e2e1c5c18e071e7d41e613d90791b2e302c028844b0d2d352e1848d4aa0f3315483c50d187323d32717c3011a7142e63128cd0a0bf045436c81169dcb14042924ff38c4a3b8a74ac6af19be3a54350869d0be217cc2f385ed0d6e1ab413b90c3219238141808ccd0d6a3fcc2e885d918261aac34c90cf19a2189435c83430d4611dc2598ee51d563df2772cf5d1a6e3afc7724ff38d3242a618086b5199a433680490cd1db93a563578cdf1d2a1a742f885f321921ab27d8c6fb1ec5432635b8cf104ee380a74ac6af19be3a5434e85f10be6432274ace9500de01e462e86990d5e052434e85f10be61adc3568301199a0c2413b86b52012381435590cf1b7618447d88f5d1a6e085c7a690a91e6630346d38d2c9f631abc34e85f10d6e0c0435a8ccd0d3217cc35690090d56433c6dd8fb1024e182c6688cff04ee38141848e9502920514037807918ba337c755818d031638847258ff31e6634b4703834720ca30327f9c5f30d5a1ad486785f10d6e09dc7028cdf1e9a16d48328ff319113a5634c86af19be3ec434e85f10e3a17cc2f385ed0d6e1ab48618277060233341858e050d6a402435590cf1b7634ac60286111d2a068c69b821720be366c34b844b217242a46068c0b1eb23ba471750a984862da415887090b713a56357869d0be21adc66f85f30d5a430c18086b5199a1a6480486ab219e179c6958c6b1d5606043518e950be21adc2f986ad04ee17b438e8cdf2151433e2bd8583215943362bd8583215a1aaa832c6ad042e)))) (q (q (ReplayFast.packedGroup 6 0x2f1e217869b086e09c435a8bc70ba2175c867919f0d72468460b8b3f205f1a8c25284fd205d433e217869b04e2433c35690ad99be42b25e3c42f0d3610dc13886b51b76371c1f7862b0c4a1ae48d090cf182e2cfc35686a3094a13f42678f9b178e4032856c5ef1c0540be8178f9aa1c7176c6e34b55969e379c5bd8301028e0c2c0a68ccd0d5e2d54654919721c639b425286990d6a10dc217869b04e23d148568ed11cc6090c7138c051a1a305c7cd8d170d3942b685686ad19cb17cc34e4b558d5e2d3c6f38b7b0602051c34c842f0d362d548718ff9190d438e27e90e31cd93fe674a81b096ab126434e4b4f8d5e2d3c0a38b7b1bce2d547fc8eab0a4a126434e4ff99cda13f48d34b5582960c245aa90531ff232a482f849f0d5d3fe62928b4f1bce3aac2828b7b09fa051c6d486a316aa0c2482983010d6a052c6668ff90d3215ec6dd8ce50d5d3fe634c86b90612414c7fc8c8922ca45327fcc3010d6a052c1858ccd0506384470580970d360f1c6c88f890d5a351410b82a70d5e3b447318ce599ca34b25aacb4f1bce2dec18086b5028e052c1858ccd16aa3fe42928eab0a0a13f459e8da90d721a8c8698ced1ed630245b98e111da2382c34c80970d360f1c6c88f890d5a35148d44ff999523fe482f4b3d8d6a3aac8698ee30d313fe624f86ae96ab0c24185814716f62d3c5aa85251ff21a728a6cd4504e245325aacb431d56141427e8da90d4633b45cf8f6b16e630445c28e0b181a1a745d586990d36025c1e38dd719f23ab25a7c3010d6a1a746c086ae9bcf2dec18086b5028e052c1848ccd1a12464480f8de70d562d3c82f8b551cda414c59e810f00761a6434b83cd231a1a746848459099e13447fc8524967b1ad472190d31b8d2d5668484fd0a4a1abc24c869ca3573eec8d54b4f9bce1aac1808b7b028e052c185814d061233346848b4f09fa149424f86ae969f1ad45a786251b8e176c3574b4f8d6a46447368da916461a8c684901f0d721abc24f8dcd0bb6149467691431b8e414c5a78b5509a6449c5c28283167a382c606869b166e41e434b803b023235a464281d3164e3e9c35d5127970a2dd48934de786021ad466686af221a36625bdcb7b0d560c046668de70d5d406e7218dc69bcf1ad48868d9896f70c0435a8b7b203e4644684814702960c246668de720361a8481285251fc646b43578dcd1c0e31f2812c6af09321a7280dccf11d7e149480d86ae9bcf2dec80f8d091bce3afc357852509321a7280fcd091952407a6f3c6a1067e0c0435a8b7b2322051c0a58309199a46b43578dcd1c0e31f28c8d1911bce40925bdcb7b0d5d46b6703905e96f72dec34c8d37235a438c29251ad89321a728d5cce5021d2dee34c86af060234dc8d38b7b0d46140435c8fe31d7e1a841ac81470612333480486ab1c0e31f4704836b19112dee1808d37234e3afc1ac814702960c2c0a68309199a0d241a586af0d421ad47038c7d1a8e33fc7f68b7b1b8e2cfc69683c7231e370a8d4c217054d469e2928f99195206c28d2cc09234733fc8ce51a185060ab28cfc6b50c4a19fc6044df9832e37e435085130d7146763508da11b65337666e869ea33745642288c8aa3331a642be8dfc9bcf0694684867f1bce46443518513032e1a82732cd4504e233e48a68698a08f411c7325197834632a48718c86a32b1adc1a082651a4d464e1e38698a32334240d28f98a143414c85051458d3215ec8a2518f872a0e7434b803b0d5546361ca83cd1b85462e1d48f54a3131ad416b8daea0e317c435b4eb78d722c7c7ff90389daf1a7c0958fb31dae3ada857c6ad17562edc8574f8b849a1aac1cc86989a331ae468c872b1f1536367a38d8d1a421ada6a2cd4520e21a6a8c3c0110d7546162ca90d8a3070f8c3504e298d3238a479c4d8587be0f6c6c25047985e411a8c0cd1d1ea945fe1698e06a2fb35148bdccf904e23d528bcccdf0be645c43564bb59f4a2ed46d4517793ce425c4f251759c521a8473e8e071a8d45ce59c8db2a2d3337c2f890c2a1cb1abc87291690d5a337c8b885f10d3945c635b826d1a7145be68485191d563d7286bd0d71eb145b61c983950d5645ae16b810ea2d31a742f986aea21301ec8844d099a121a627f0c34106963f828b3cb45182132a6654869ca2cb33e434e51638d46345c7588f9b0e4a3e4a601c3a3180545867749152a2bf0d0c852515d8d36351486c4cbb8d3215c41f08f389f7f3a3c7df4f69874a3da2731c6f91cc53a7e74f8cba96372c6c45a50e7963622ca624cc4921cd456e09f812b1e914566230869701be117434f5071a0e209ec35b4d09887234243524b4186e22d02810c3492041300e601869a9d8f3b1c34d514da29a1a6a888d1110d2d35ee6bd86a4a26744cc35a4ff989321aba6c0cd810d4944ae8958698a1ab435434d50dda1ba1a7a818c4d520613fa633e8fe897cb3aac5f24fbb9f763fe26a5c2f11a9533be67786aea0f741ec34b5157868e0da28aac2651c062e0c15651538d4606141a18e6ca2a30c5c608514f895a3d22806c5eb201944f64f589ed227a279a868c50122852f865f08dc69be71a641e38df321a13e3616b824d1f193a3e84a8e8f0d59453621783c71ea9452e07782d1022534868728d20a2931a9421b86a509fa3e628a3cea31515451621b8f4ca2871ae46fc8ce29fe7) (q (ReplayFast.packedGroup 6 0x1ad479886a5231e1abc6688fd123561ab40a5814d0612345431285d70bb21a84355869d216241b47af8f5d195206047fb506d8bb21aac67b8459185e1a5c703911f807634b26bbc6af1fa235dc34e84cf0bce33da6bbc6a51af642446bb518f9a1246ac3568f310d4a0c0435a814702960c2c0a68309199a463c88f80b9221a2f7c355919b1ba641b48548dd721621a72854c6a117de3ac460786a3184210040c08da906920d2c7038c0d200231ca836c69d0d4a1ad48cd8dd3221a1aac5ef80b91a1242c483684cf1bae11645f78eb121521a5c60786b90076100431286991da2319c759901a9ba70f1c34c519b8ae21a62836c4c11d8d42c662a83a31fab3f5485850a997de3ac4854511fa31e351468491ab0d5a3cc435283010d6a051c0a5830b029a0c24666911f03421abc34e8cd119fe41b4312862b0d72466c0838699078e3ce426c84df099e116c67b8459185e1a5c6b6915f19c633b47088b95002a30428cdc6b519a218ac3128d090d721a641e38dfd1e72136426f84cf2336116c67b8459022630bc6b68b4718222e7c8afccf122bd41b63578cd119fe1a740d086a118fa381c83686b9067e3812836cc2f0d3a33440d08d090d6a1cb47f48d2b19ee41b426783c70d31447e6848f310d4a0c0435a8147029605346668f650d3a1abc88f8dd30d72397c68a4dd39a1206340c286a10d46129434c83c71bfa133c8cd810ea23f46ac356911f0d3a0bbc7988ccd0602052c3528d091eca1ad40a3814d0612383435c818d030a1a8435184a50d320f1c6fe84cf2336116408b8d6d1732374a88fc69d231e342479886a502960c046668699078e37f479c8f4d223e043c23884511a2a3d8426786b909b21a840c68f64a23f351479886a506021ad46668e431c1a3eec7b086b90cbe3d947018eab031a061467886a10c561364852845b099d463e35791ab0d5a3cc435283010d6a052c0a6918f223e1a728c7cccd060205340a581471e621a948d586ad231e1a8484c86b519a218b431286b91eca061435184a51a1202e434c83c71eaa37f47a684cf21b231541c28f2f222e3cda84ccd090d6a068434e911f19a218b431286b90172426434c8697078e37f47aa8f8918aa3cdc0e08f2f1c523ac42058ebca23f342405c910d21321aac34b803b216231547aa83c70d31463e68491ab0d5a3cc435283010d6a051c0a5830b029a333405c8699078e3d5462a86af1da6463c0d0869d223e1a5c8cc910d0d5600ec85851998d2e1a646688dfd1e7233fc79b84e3038236cc7978e7ca31f0f1c7c486a50d6a3d94762818d0d461ae486c867d0aea397c8c7506d85de33fc34e84c1095a1374351919d0be20d24600c2671c053f463528fe90c563f4435c4cef8cfa176c6774f518692380a767c67d1d9d3b4e34c86b50ae23ce45f38cd0a153303c20086a3030a0d0c6d44ebd9d7a36a28b0c69d1eb2302c8b04fd1a1221a82759c6a30d4a18d475981a10d5e36a433e8fd09d671a947b28ec51d56340a8c7c6b51b76371c2b885751d621a8c764c181030a3b2435051ab8d5e17cc34e512d8c6a44b2798c3010d6a3cc434886ae96f71a846a386f31b1546461a082651c05465e0c68f96a29b166c7584de78d42381c63e4f85990a1b347c24f3186021ad46668f311b76379c2ed86ae9bcf333418086b51e6236ec6f386ab0bb21aba6f3cde70d420c240a38ccd06023cc46048cff229a465c63e8e07185e03e46549191180a2dec0a5814d23562fe48c7869d19ee418462a8c0307521a5c7598f36a31f3334180814d1e6245340a38de7181233fc8cb8c7d0d420c247038c2f23562fe46548c0516f6463c62a906121521a728c7c69b232205341388d96a35734ac357514d86021ad46668f31180a3eec6dd8de70d42052c0a68309021e04547038c2f229a1aac8d5803b0d321a5c8c783cd085e3b4c267869b1bf631547278f51180241b28a6c3010d6a3cc46668dbb0bb21aba8c8cccd06021ad47988c0919fe3eec6f386a1028e052c1858d092322407c6d9914d2356043c35586992332463c1e88e7d1bed453666683010d6a3cc46dd85db0d5d3cc63578de70d422dec18086b5028e052c185814d0612333434c90090ae23b442ba857b0d563cc473e914d169e34247fc849f19ae1a6c71a83c70d5a370c10b826d21660abc62a9127203a36a27fcd01f20121aac35091ad1ff21a6c66b84990d393fe668483c71ff2335c71a86ad042e09b417782af224e36a4629901c9ff3126434e4b4f8d6a1a642bd8ed1169e0f1c217869d22fa38128a6c3010d5e379c8a686a09e630c043578de70d423cc48a6c6b5229a1a8c2819191232e1a7424c8525190e10bc7fc869aa29b340424c869c9e630c0435a86af199a40243558de70d422dec0a3814b0612351c6d98cff1b9a371c7988e430ba2381c6178c13229a043c8c7803b0d2e0f347698d95099e39b45e88f511d5e1a7462a8e65215d453618086b50d5e333480486ab16f6051c185857b0aea3b442b8914d042e1ab471a8271215938d634d842f078e38d46c886a320d636a28a6d01f054e453467d869c9bcf379c3574bf397e63e6a6f3cde70d560c0466690090d312d3e34d82711e8a449c1564de79bce2dec180830b029a33345a78b550d5e1a6435a8437085e1a6c1388f45178e3b4473182431c4e30142eb8c17205d) (ReplayFast.packedGroup 6 0x33c419f8c271c0e303c641840d22ca121c7c951d78d5a378434b4b8f94261ab45c790751dc2475a7a1c6a106261a947a190b51b820d045c28ce321a23a426e0cce91b823f328f9c277068638127ecc6a1062609dc7b18fd9067e0bbc7014ed99db21a728f8cf0b1c4d39f63f48e7d0fd547be70882aea3db0f3484586ad18ba0f1c35b869d0d2e09bc0288d970d4a479435751eb9cfa36fa8f4c1bf1e6d479e6588fc1195a431c62488af204a356c593892f1de23c644ef8f07188e32ac65988ab193e3bec65e91b3124e3c9478f8c372362276c77f89f513fa27ec8ea81e91e2e317c74c8ef71d4d47963469172a117422c3574efd9e2e365477e4ee58d0a3b928f1c319048e36ba8f0caf51f6d477e8d790fb99463a8c87d51dd93b647528edd1b311a632f27ecc2fd1fb147661388e64a3af3bfc6214ca1981a384412182ae98bf1a5c62f8ca1001e004c35d51d5986627c489e91d1941647426cacd950d2d474e44a91b111563a1c61b51d198b644da8e7c2ff1c694736141827d21f1472e38c8f58a3932d0c5a28e6c9fb33a247ec51c79e3646ba8e2cd671c4e46628e1cd671c4f30d483c4e8b8d5627947458e2698b3204462c880e9c4f27bc713513b851644ea8e0ccbd236546fe6238caa99d722f467588baa37b1fa41f287eaa3772e145c59142a3730c4c6d751b79e3e46d661b91b098330e5c60c4e5d9cba203a64eccb51d4d3e167c286969d533aa435a4fbf8d6a09348c44cb7986627c489e8a05226a28048c68f1b194646bc5448ea3150e3a7a81dc03b021d3a7e5628e9ea11717cc34e4e8f9d1e422a743ce87207544f6747913ca18f431c65b4f1d9d0e3c728ccce8723323efa825d1992095420e74390c71d1e420a781ce87218e3c0a750ce87218e3a8277bd0c71ded3bd68638ef49d3b431c74e4e71a18e39c2655d0c7195530c67478c309e433a3c7904f27a3323c9a619ce8f18653ef68cc8fbc9d37431c74d4efda18e3a1c77e4d659d0e431c6b24f199d1e3c62753ce871d4d32c66588e8719393bb67438cb11dd946ce7438914a3633a3c4e251afa33228d258dcb1b11993126624889aa04b2c6c4674fa79d0e245a593ce87123141e674789c6966f3a3c4e4518da33228da869d19914712cf66248898a2cb34841808f74a01b2b1475b517381721a9424c8cd69d7b00ec0894e6393de27545058e62a1f31a8417e82ff202a381c87c8c0ca167033c06c8c109f633ec476a4e5d902239748594f3b8d7209c46fd8f3b1c6a1a8c75e8f9719c613f4708912722e538d635c808b1c692cfe6938b931c05378613b8de09aef45640698f749c9b117c2258c129dff46644ef89db13ea28247898c5b1dfe393451b91771aed46861898c7ca19f381c800502f9bfe3e526edc5ed1bb540068008c7c982f15dc6cc4e2793aa398e4f59137a33244da620cc410d3d2f1e21a86950a4945e62f89178989f3f2c6275137940e44da5aac6a3026a1a8c0458da8a273396c86586a0a12b31246588b1b1d0e3a3c8cc88cd1ab624644978eed1de23c64451889b115e23246b1891712563c3c6ae8f051392325465988ab118a32f448a89271e22359c61a89c713be27cc8738f1f186e27144ed89ef1416316c84a89d5210e27ac89c50e79d0e439a71dc69d0e32302a84acc49163632c48cc8e8f1d0e32744668d5b123224bc7788f191936228c44d88af1192358c48b892b1e1e357478289c913ba27cc78a8cb31156231465e8915124e3c446b38c35138e27644f78a0b1e263bfc51b8ef3140e27ac4ea89c5186e3c7c873cf251e4624dc7538e33193e32d2658cb1b11a632c258dcc49163622648738e330d41439e6248b1b1132439c8a0ce5511453a1e74391410d3d3a3e74786ab212a38ec3564f9b88b6186c7a34cfb9c223222856c10f1a3641fa857c46f1e66043a732cd350d6d312662490c790aa3424429508ba3321a7c743891d118a330448b892b1aaa359c61a89c71c9a271461b8f1f196a3c9465f908a9c7738ec86386969d5f1a7c25290dc97a3136479c4d959942006462f4c53a1ee3a2c2a28c0ea1671034351509793be27cc4fa89e5212e276288ecca31d462a2488e4e35811e38446068ff98622338a5a7d11b1f6e30fc7378af49cbf317472f51178a5a445a89cca05140233246639138a3171a6c2cf918aa33328cc6da8a309d7b1a948758f969e5f33fc3128daea13305648d58c8a9cbf0f1c6a7501b85de3042759ccdf0cb63f6a854c52f1c9d2ea65d48dd8a2b3456434e514d8d363d548a68d90a19b151c866826d0d593fde1ce8698a2c332a424c8f5e9aef275477989f11409463e2808da2a11f423c3524fb989321492690cd211f7140ee351895f222a40ea798c69b0b32462a8d5d1ab0d363cc435280b9231d2fce3518d1717e64292666ce0b19993f4635186b922a60d0c8298cec999b0d2c6d4518f8602463c35a869d0d5e1a648d485f30d59463e8c791ab1e621a9418086b5028e053466686af0d3a33447e88d770c4a1ae48b085e719ed458634e8ca90d3609c46cb8c550bda45826bbc3010d6a3cc435286af23561a6c35090910d7219f474a8f5ca0db2de460f518f9e623d7a8d5c3010d6a46ac356918f20da1a648d4c57b1da215f4355826d235141b68c78f3106021ad466686af19a241b435c8d77078e1a62836cccd0602))) (q (q (ReplayFast.packedGroup 6 0x405c59386990d3e429c8a48f99060202e48b050bd893242f28b0c69f0d3a1abc8b090bd1d2a31aa7ccc699086e1a7c8538b2722920c046848e9518d52c9e3578ce5164e1ab435791690d393b5e5438fc91d4540be352869f1d2a31aa593cb270d4a02e434f90a7164e1a941808e9518d5305e66f910f1c052c9e35086990af6429c34f8437164e305c351834b069240bc06680d51dae37fc0c08f989daf1a84703869f0256427c63e90011c12348476b502f8d4238dc700902118ba3eec81790af1e99305e357869f214e1a645938c171fb21a746b991690d593f661ad835706b21abc34e843709323f6484385250d723aac83c4c17964e1a6421b869f0af6429c60b8d4f18ba01e40378c710d561a7435784370d4215ec24c8fd9210e149435c8eab1fc23f8c6068da1063e40546a585f30d59305e59386990d3e429c35783011a4238242bd8edd06160c2460b86ab0d3a12642ed84370d4215ec7ec85251fc23f8c70391ad1a5a3ccc0d186a1218a4052593c6af214e09c4702869ca33f3484180919ea0f334e47018143067e412a5c5cb8b1c052cde7018ba519d944f6619913c9f3310dc7cc5117a22e393a8c6c0e32215434e1c98f4c9ab727f40fb89fa9987231477d9101209a422a853c6af214e1ada817c181205d38c635086b5063238c46d74cc5998e3ca45448f011f93471c7e48cc49df30c746084fbd9946471c8a3d1471f793c9e7938ef89f7b3ef477c4f299e4e3ca28d7cfbd1e51331666291aea04b40946614b1b9636356a64fd0251ab5312662488b0996731244574b3d967a22ba655ccab196539c67388c9e999333248694cc7998e463261dcc3b166d30e661c90789987330c5934d5b9ab62c9a660ccc11f4d358e6b18fa6995f32bc86351a7a34e3d727b4cf690d2d412e82586a0a31f1a0c8c75155a2aa1ada75aceb50d3d316e62d869e9c6f38dc34f51e3a3c61ad28dcd1b90d693e6e7cd869e971b2e348505191a3221ada6c6cd8d0d3d439e84886a4a2db0e448b64d71a2b235c268fcd211a3d47668ec86b6a15f32a48574fb19f621ad273fcd451cfd3c1635589e720fa398a8d9cc0d16de4052898ca77226229e265ec8a3167a22bc8128d5b164e24bc44a88ab1196358c7d3892b1e1e231465e91b3124e3c447848f05166e311c65590e71e1630d483c89df13e632c47868f19192a3c7c84a8c3720fa46c460689db23aa30a47754f3b9e7644e284bc9f3212e279a65fccbf23653c6e78d8c3f1cdd3bae78b8c0f1dd63a8279bcd8918263cdc6214f139e26434a88ecf05166d47464f591d09dd73bac34b4c4fa0ea3bfa744d0471ef142b668d90ad20fe3a2284fc6a11c0e427c6085135a26a313c88e50d187ca303a6e0cf331a593cee61291bb8fd21fac8de83d9181d475e27084729c8320047204f438692381a843c4991dc92cd659a8b36a0af1ad42e8905698b703340998c8a9e2b3c5462d9087141141563568a1320a9376662a8dd898db1ad42be8c6c9dbf1a847368edf1756433a78dcc33227a27c45038a01226a3c6c88ed18d235e44728a7ccf7229d342e357854d1a1547ce7708c231af1310634f844918812cd66ae8f049e6f329c77f5173988e45ca5c2c3091a9d477e89a8f21231a313c8ef51ed995647b25becb7d170a3d128a1c6ad1426420477f4c85911a411c4454e6793fa27ec83a81f503d2399a685c5d31a152e3e5098f151dc2310c3569089171d32b665690c6a0ab415477f504b81aa3b9c703831d18f92e3e5c7904b182146fe8df8c9e9bf737ec65b51cf8c4a346260bcc170d69479608e8c10a2e732ac8b94de199be34e286ace67022937ee6fd8f16a2e73c5c8f6cc9f1bf7327474c50efa18e32b4657882b211a311a779cef32319422e6558c9e9b2f365c1e6869721161ab402883c718ba43ba6cbcc5d078e422c35683cd0d2e01446cb8dfb0d6a1abc6c0869c9db31ab4028826f1b3937ee1e6869721161ab402883c718ba43bc6fd4c65807631926fdcdfb1db21a946ff83cd0d2e422c3568051078e31746cb8f989bf71a94357868d0d6e422c356871f1db237fc1e6869700a231746fd8f969db30f3434b908b0d5a01441e38c5d21de422c3568ed9079a1a5c02883c718ba1abc6cb8d810d39365e6848d96a1df02e48774d9784de365a7fcc6b906863fe285acb85216a303276cced9079a1a5c84586ad00a20f1c62e80b904de365a76cc69d1db247b41e6869721161ab41e38c5d22e61aba7eccfd90d4945ce352849900a209dc8b990d51bc237ec8f28f971d7e13f469391cf0d45403680686ae9db3422c8f683cd078e0f441df8c5d0d5a09dc34b80511db21ae434e91730d5d3b9621b8ee49db33b6435682770d2e01443578c8522e61a72642cca90d2e321486a8d0922863e5a642c6a106261a5c07d8107020231f46b78c851e6e2cd45a481bd1c222eb483f51438d420c4c8dc90f51ec60a5c5d69143068243e276cc6ad1db21a8413b86a50d2e0144357869d093e11448b986b90be20c4c7df86ab0732177c23980f1206631f48b28fe71ec641fc082810d1692321276cc6ad04ee1a9434b80510d5e1a748b986b91db23f6621b8d82a2e71a9434191731b2d3b6634b86ad1db23f6416986a106261abc13b86a500a212648f986a31e86342466c8f970d06475c85a91bb19d23b5417f8f3b181a) (ReplayFast.packedGroup 6 0x38d2643c49919ae1ae47cc86b704e21a841898c87239a0cfc1a08fcd16b643e48bc4fcd8d6e09c47e68cdf1a25473635c86a106261adc7018d2719da338c5d291cc990f37fc0c68c86a3b33e6435b8271202e365c8ec8d390d463ba669091ab22452ffe35b82fd1a71454680a8ded22a1465e6ff9196a33f46ac7b951bf90021a647928f2312723a9c72d91bf196934065028cb51de63a9c7948e9915123c5c6808f009c7b085c71e4cd99ce63b541698ed1049646ee6d0901498cf0e441cc86970d5600fc633513796363bb46928f19125e355c6ae911d192a3f0465690c31192358c4958d551ace389c4ef89f31e2a225450886ad10021a644ec89ef14163c4c89b91af13d62a244ea8ca3236a3bcc78f8a051e4a3fbc49391bb2382311c462908b115931e669091ab18f1472e8e5869ca05f37fc0c28f969c6b405c71a8daa969f2b1454286ab13ce40644f789d5140a27ac7798a01238e3c045448f27201a310c6a98eef1d462d3a601cd371d7e14927cccf990d5d47a634b80d923d134068e3913d14013f761a18fdc99cb2f4460451ed8d3237f401d91489f8f405c2528fc71ee530ee58d892f1aae357465988c91ac624ac6aa8d67187632c46928c311c4e277c7838cab115623148e089271e4a3c7c8da89db1dfe27d48ea8ca71e2e44148f64f8b9da23e2c7a64f998be21a72685c5fd1a15334e5628c3e99e70b5c3554fc7a02e365c34c4db78d720c4c6db5025a04a1a62649cb651b253fc653b8ff114f13fae7f586b4977b37fc0c28c86a0d341a435a4d69966635a25e2cbc50d4639ec2688bbd0a2a324c7e38516979f2f3c7a450259e721c546e14c339cf61a8a891c4a51ee5405e34e901719be448c6cf4e9d9f8232b444a88ab1d3a47044938ef71d4e3c8c78f91b51d323c5c89e8cb31196358c4958d551ace389c4ed8c3313e2281c812892f1aae357488e8cb11a4a3c644ef8f0713e63c546758cf2a02f1a7c80b86b5060241cc35b4b738d6a09146d78b7305593e367c686b49be31a641eb83bd1b852d3e5438b4ea02f405c6548df1202e1abc24c869ca02f405c3578cd319ad405e80b8f990d5e339435691a90d3133ce6799083198a310a80bc69d202e45a435750178d3e405c069869722b21a747cc8271029234043528df101721abc6548c03205e19f435c8fab0d4638142f6833f1dce30b4605502f8d3e340435280b91f320c048174d019a021a443574d019a021a7466c84990d5d336605c8cd89a03340434886ae9a031a7468084990d5d3406690869f1f320c04602869d202e052406986971806050c8ac8d01233e1ae47ac8bff1a2e3ba435191530686321c6ff8e6c9a03348434f8f990602302467f8c050d3a405c0a480d30d2e300c0a180d522b21a847ac8bff1a2e1a8c68090611e8631f280bc69d202e45a435750178d3a405c7cc82710d3e348418583011c563d1435280b91a1e31ac3578eab19a2176c68a86b921221a847fd90bd18ba01bc0398cfb0d321a5c35584530722475c74050bd991642f435c4f459c563d1434886ae9e8b1a7c7cc8edd0bb61aba715c69f1f320c0471586b91e8a1a9405c86af18d619f474a4f459f3238ac35c8e0d1e8a317433f8e6b1a1202e47a690af19b139ae3578e6b1a421a7c7cc83011c561ae433f8c0919fe467c3508e0d1e8a051462e830b0d3a36047a68f33021e33540d1919d20a2463c6664cd58d3a126433f8cd49b033e6434e869904e234dc7024e6b8d3e3e646908301202e09c464486ab1cd61aba715c69f1e8a01cc34b86991f320c2c80b806f18ba0c04690869d04e238ac6c086a501721abc67d82ab21223eac81a8cd11fa61aac350862b0d5a17642f683931d0231341eb8f3509b214ac5f98c0e9b033d1462e8d811a123d34799901f0d221aba80fcfbb203e043a6c0c69f202e3d140378f9906020c2c690827119f61aac73586ae9e8b3d1434e86af017234246c04f458d3e3e641808f450d4a1abc6358f810d7219f474a4f818d3e3e641808d210d5e33443528c6b0d3a4244350862b1d56322c85ec2710d3e2f3435790bd0bda457a85ece050d5d3d167cc869d202e09c434c86af0d3e0c041858d210d2239ac3558c891e8a1ae48cf86a11c6e1a8c8c78d37182d3d1667d828304fa1a7c6458f451cc204d421786a1217a1a8a735c6911b3144ae799803b22552df66218eef1ce93d166458f4516fa39aa875ccff21d63e02806d00d19953ade75b8cca9ceb39d46654b1f963e332a7fdc5d51ff53b5e7e58cc719462a2476b8e9e9d031a642be8e809f331adc891869ca29315f4355512ba2561a5a5aac8c92049430e44a8c489cc727746b38f1f13e6389c8da8f1513b2398a80bccdf202d429e34786ae9f0b2cec7c25017a02e429c34586aea02f405c86186af0d5a17cc34e50178d3e405c85383010d6a1a3c3574cc59f96331280bd0a70d6e1a2c35751e5917a22ec88091e4999b1a8c09581811999429e357869f214e405c35a830122d21a728abc2ef22ad45a68b485f30d593a5e74b869ea123424435250178d5e1a74853901704e235ee66f85f11a712c9e2eb86469737338c5cd8f6aa02f1a7c34c90170d46348459390a706023fcc35c8d7b06863b8c18586af0d3a360c0c28b551c223a4a6bdcd09086e35ea80bd0170d5e17cc34e50178d5e429c35682770d3a)) (q (ReplayFast.packedGroup 6 0x455e13391569d1b3a3435a4bbb88262eea89fced1227d3b0676090169e6b3b6435250ef994a43ba72ecbd91cb94506659914121852f3e34f8449179e3d625a3d05f021e2d1c6f24d1b8076346c6f2810e9fab1a5c0258fd49fa700ec34b83c50d31414634c862d222638a2680c6ab0d5a06dc8138ba91bc9440688090751a012f267a38bc91ee5397672e90610d3532be6528cad195e41444154d97878e365a666c2991c89365e6cb869aa36f27bc8db50e38d6a18948715051a0c2311a66ac1351c21404680886b49b031a1c35750af8d4a06347b250fb9f96331c7e490fa9d77342405c8ebb0d3539ae5ea8bd30d32444c7a64e819a4241c466e4dd99bae36446ec4cfb9e66390c238810ea17b12643574d659e2e359484689609ad7348430b8d6a98d703340968c8a9cef1a6c34f83d30d361a7c22c83a31d8e39da7a2ccb91b85460634d83a92301387634c8ed91c393f9e7f388109c573ed47a351b7a36e4742880d1010d39438e87186b4989f1ab45098c4e9e87247c8d5891ca0c3204481e880e99a7310c8e8c9dd13aa27cc8e84fb7a27a281c8314c3d95ca30f47778fb715ea334c7374fcd93e227bc8bb89d4a263354c89886b8a39b194c6a44cd99cfe3d225deceff2019360e350818120413dbe8608fa49d7333fc671501b85e2406a5dfc6a3177e3ae47588f6ea2a32a247934d318d5e45e434e4c9784fa325a8d0c141234138ee34d8c0f0b224362739ce730d6933d65e68e0ea1373034884909aa027404c34e8cf51c762fe4698509b8272426a87fc6b7061609ac67e512b9db244ac34d51138776444a67eccfd0d6d430686090fe99af44c48b94c4b98961a6a8b9cca5195a32cc4648d63125635546b38e27112a22ac46291c1124e3c9478f91b513b62c6c4978d571aba44746588ef11e32277c78390971e2a3c148ea90b722e53fbe5ea8fef22623bfa8c2cbd523093b7e7ca8cb898973ac4625518f8d6e0d0c8be8d269fcf41ac4074e519ca23f9a5ddc4171b863d345ef8bbaa28f1abc8388ee497772f8c5dd50639de63f2c66291c7150a3c0483191469c6b1b546734f7b8bda1aba772d1790d3930662a783a118313e5634d859d07923d526afc69b0b2a357a82cd0590d4541c634e86af060241c27deca051de6332450090491f7944168828e330d413b2e2ce8ecaa0ef0e8c1e28dd6a1ff43fc83b4db197622e3460850c188fe430284bc9df212d38e68518e390d5546868d086a09ab309946ac4e3f8d722fd45fd8bfd0d0238fa73dc6a1184612b43518e7b0692060484f4d719db21a92855d1590d6a36ec7dd846d021d45167cf8d050559320e25286a1031a320a8eccc0f17d243627b7c4af1edd3b667cc86b71db209c466f8e029a6f34848d58f729db31abc7cc86b71db23afc34c8d3723b21a4c21b8fb90d393b6666f86af1db21a847cc86b7202e1a6469b8d9723b24514799857b0d2610dc13890ab1a7646ac7dd869d1f723dcc6b88fe31fc2044c70382fd060e38246d08db09db31abc80b86991a6e47642bd86931f321adc13885db1db23e546dd8cdf1a753b6624f86990d26300a7cac49f0d323e6435b91d91a6e10dc13890170af6365c3508cdf1a7642ac7178d1306563e5476c86b91dca1a8c1a581811b4236fc7bd4ed98d420d040c68da11b7e3dca7cac6a1093e405c34c8d37086e3e6435b857b0d26365c7ca8fe11b4236c47bdcec11ef547663578d3723b21a1434c84371db214147dc869c9db31ad47cc86b71db2476471a82ff05fa405c8d58d2104e2380c34e8d370d0a1a6421b90171b2e3ee48c78f731bfe1a8c73d8ede9db31abc69b91d90d0a1a6421b8ed90a0a3ee434e4ed98d6a3b6469b91d90d0a1a6421b90171b2e3e6435b86a119ae34848d582fd22a215e435582d70d3a3ee468f8cdd1fc61a5c7038ebca2a31ad47cc86b719ae0bfc17e86a11a6e47643428699086e405c6cb869d1f72463c6ff8fe31fc21a8c6d0915099af337c66b4ed9a02e3e6435b86991b2e3b6463c869c9db3337c76c51d999be1ae434c91d90d721ad435083131b06063434c8d37086e405c6cb8f990d6e2ef466c8ced174a38d469091ab05fa381c8198f729c6b1adc1388d2699b30cfc1a0835719b12ef66c186b50d421ae40c68699202e365c7cc86b719ae3ba41388e029dd30bf48d58d21067e0d0c70386a319063dca6c1c6991a6e10dc34e8d830d5d3b667cc90aa99af3e648554d37a02e3e6435b86991b2e34dc34e8c8722f21aba643cd2123563d1a6c9c6ab0492085c0d98d929a6f1abc69b86b50d3a126480b8c870d06335c224845b1f321adc1388ddd1b6a0a9c7688cdf0bce34ec6954d378d3a126434c8c870d063e6435b82711a6e300c7024d378d3a3e6435b82711c0a1a8434e90170d32321c34184590d2e3e6435b82711b2e34dc7dc918f1bfe3f847f186a319be17cc5ff8d131db245443558fed2049321e34c86b9190e337c8ec4c879f32321c34886b9202e1a7424c86b704e21a646cb8ee919be380a774c6b50d420c4c7df86ab0d3234dc19f8341232e409466c82fd05fe3fb480a4cd98d6a1a841898cd8990f1a7434c8c870d3a3e6435b82711c0a1a6480b869d08b21a5c7cc86b722f234841ab90090d5617cc76c4c878d72126480b8f990d6e09c46cb8c871806349c69091ab05fe3ba47b986a3177a) (ReplayFast.packedGroup 6 0x2e1c7e74e0b9c163f3c0574e3d84da38f25e3c26b1a2538b675a869e9ee7365c2528f729b7b365c6c64c0791a6358a868c3d921a1433634f8e010daa3a5a83bd0770d3532f665e86a4999b1a940c28f649983358c66088d5222a2312669cac50d5e2ff48518d7919a535d684e8c0e9cef1abc2f8869c9b571aac12682d72051427684e869e9ab3356435b4b9f852a338a87dd13d21f5379e6e690e31bcd44ae355912b021d2e660878b99022d352635184a50a1a3522640c8ab115a228c72a908a9e573cac2528c809ecf32a485e8f66a1db365c80b869b18ba0f148764b9d8d3e365c26450df9b4a437c05c869aa1bf1adc35c830f0686338c14b90de9a87044c7998d431e99437e34c8d0921be1ae418786b7068633b45ce8b95173e338c19e8daf1a420c0486e869f21d612f46d591591976028473b8dd51aea333434b4e778d3e2e5408991ed1bfa1a5c73b869ca177351470250df8d321a8435c830f0d6e0d0c67690df02562e7c6ef8da50d3e365c35b919f18e934de5728fbf1dde1aac4f28c432146474276bcd53150a3b5a7f5c6b50cfa3faa8b5d159204a370c8b586aaa3d71a6434f8d971ee647ac79c4cf39da2466c2b791b919e61ad28d1ccff062633428d3ccdf0be217cc69c86b704da1ab26b2cc1b211632d47538e991ac93bf609381911ec9450e84b86ad210228247898c47211632d475389291e4a3c7c8da89db2286310c65b8efd1dc142d60c980b71b4941ce2528cf4a1a70f148694da59b4a06c25f0cbe11b753fd634c8cbb1fe9368e70386a11bfe3afc28291c91b4545ae799916aa33f34848cf5071a0e2365c2be869d20e642d4356826d0d5e0e6479991a70d46468c35c833f1a6e456466f91791a763b747dd90091d5e044c17e900a9a6f365c34e86af190e45e28d1c6af0d3a468c6439178a34f1a743578d970afa0d0c35c91a3190e45e2839c69d0d3635c405c8bcf1fb21ae483991a3234d41c6654869d20e21abc2f68f990d6e15f46cb91bb1a6e348485d8edd0c8e43345e48c06a16b17cc3574d378d3a45e435751a38d5e11248d18d3722f1469e35b869b190e337c6cf51a38d5e12fc7f48ddaa0e341c435286910d5d41c634e8f990d6e15f46cb8bcf23761abc33e86b91f561a8c838818d0d42129469b9178a0e3365c2be91bb1eb93b9667f8c969fb33f647ae51bb9a123d326d2cbcf1eb945ee6a2917a979f2f3c34e51a59a4242ea619c4b118653f5e6788fd69fc33f8475f91a498030d1c6004bcfa0e61abc5e786b71b4a46ec35a8ee51a4241c487586989b4b09b46d251bb834e068c5e791bb23461abc34886b719521a6476c8e1d0d36469c6b986ad235217b485a85d90d56085c702835718063f842f38dbca1d71a7c6cb8f46a16b348476e8e2a9b7b34845b482ab054e0ccc5af913f1a5636f46028c0d216a1aac75690eb1eb2302c34f84791c5a1a8a8d1d1790d5d421634f9109210946ee35b91bb23461abc6b986ad04da38128d1d1a31db21a6a8d1c6af179e468c6908695178e4494715ce2b0d3d44968928edc978f1abc6548bc7086a17b434a8bcf034617642e886ab1bb6308c875869f061245943519125181644ac1d18edb0d2d459675f86a11fc62f3c875869f0612381c8388d210d5e1a540d191652062382434c50eba1d6321a8b2c6a11a4245947ba83090256304466d8e090d31468e8bc86aea37746ec76c869aa3771ad45e791bb20e236347da869ea37745e435750eb9b2e1a626becd7d0d6d3b6e34f80d31d7e3f847f190210d421a8c7038d2d1db643ac62e807b2375368e7038c110d423afc5cf4c71980640825e7c6af0d3a2f3c35a8c71034e1a442f985e70d5a368c67b91790d6a174435b8d211b7646a434c4da38d3a2f3c63881a3034e1a7c2f986ad0bce1ad4348848d19be1adc8ac86991c3a46a46d191a31a9e322c76d830b1f76385c2ec85d10d721aac7268d4d22561a5c6b681b71676303410b8b6aa3471ad434890171b461a7c66f86b718ba3d546a28e7f1c0a34e46688ebf1fc20c2c0a291a2979f31c434e91590346069c65486af091a121c35b8699179e350e62e8d971a852f3e76c869b1c3a1a6434e85f30d5a337c35b8dd71eaa2eec6a28e7f1c0a38bc69c8d13179e1a7c7b982fd1bb630b45e08e3d0d56409438a8ee90d721a0c7dc8fe11fbd3ba67748fdd0d413f7e70e86991f72300c7f18fdf09da1a8460886a3178a36846f64bc197822fbc76c869b1c3a1a6434a8bc70b2e300c7f18fe109da303c3508c110d4615b47038da11bd52cde35c86b7067e2cda8d6c6b70d4647246bf82fd182131c635785f10d3941e68748c0c9f0b2cbc7c250bb9da242ea843c3331a29474e87791d29fb306340c2901e9a531a9485e8d28a1f7281c87d51619d663df274fcd97099d3ad66cb8eb49997365c34c4f819b2e34da80fd01f0d5e405c35086a3094a1a6480b8d970d6e1a7469b9168a03f1abc2f8869c97f72fd45fd91049f9b276c7e6516b88d645aa632c4590d2e0b5c632509ba1361a7a5ebc3c317ad306624d8c189a17342c3574bbfa2461a7a65ed0bd1a7939765ea8e5c991b1a5c355852d191932be6578cbc971f425c5c74e7b894e39ea855cd2121552f5e5eb8bbe97e7426c34f4c6b98d61a7a60cc42d1831325e64b86b89a171a046854ecf9d9e1ad27fdcffb0d69))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7421790bd0a4a37fc65e8c450d6a36942be86ab1a7a417c2ba85711c5a043c7218dc719fe2d146458c5d1bae407481e8bb51b452d166ff8b451c2e37945d68295166d31c66b88f99188a1ad434e916b0d6e3ee42be86ab1a7a417c2ba85711da210bc85e85251bfe43b4707917d168a349c7f18c711bca1a8c814901ca2d7443c34e4c459f72451c34f4fb98d3a3ee462286ae9f731abc34e8fb90be61ab27dccd71085e1a743578fb922d632e47f18c16997335c47cc842f1b2e32e435a8c7908b21a5c22891ed22b234f408781170d5e3ee4855857d0aea15c435581b7168e0b546d1901d18aa3e1a855cd71085e365c65c86b518f2116434b845123da456469e810f1c86045c3578fb922d642ac6378d7d1a723afc178900aa2d735c46cb842f22f61a7263cc6af1ae61ab434e8d97190e337c2f8917099731abc65c8d730d5a1a742f88cdf1b2e347c8b84cb99f3235c434e842f0d5e3ee469e8d971972467c6438c7922d61344350848d1eaa375c6a28bbb22da3f8c60b4cb98d3a45e435751499da20cf476a82d7229145b68b68f33215a1a5a69ecd7119522f3c69e4ecd9d9a34e25f1cf991b862f8c65c8bdf1ea93d6e34f8e0f1eb63f6c5e6816d1ef93d16135830b1a7138b66b88f991e661a6471685750ae21aac7e98f449b3f3514678865d1c053f662528ce69c5b1a642be91470d693cd67cc88289ae31a6c7cccf990d39398e59e8c9f1192358c498892d1e1e357488e8eed1de23c6464d89271e2246fc7314f999f321adc6b886b51e6a38b43574d719ae202e466f8f991fb234846cf4fd99fb21ae48c186a11a52369475586af1d82392a8c1d1831f8e35c28c1cd711b4a3aac357918319be3f647cc85ed0be6179c35690c91796400a8c1cd712306337c7cc90171db234846cf4ed98d4202e476c8f831fb21ae46d2908f0d5e1a8c33e85ed0bce3fac74a90fc9f073e6435b8e2d0d5d3b067cc86b71c5a1aba80bd0170d31392e66f8fd90d723e6433e8ecf0be6182c35690c91c95405e7ec86b92306189466f8f990d6e405c6cf80b904e23b047c08e031d5612943518fc71f061abc33e85ed1a25460e79a86b51f321adc71686ae9fdb3fb48c14fd99ae23b6405c8fd8a3bf1aac4f3907d23bd3f1e0c08da4a10f3b448434ec181723692716c0b91c59344e26c84d1094e3f5a716c2711db23f6435c8f5f1b4a3aac34c8f99202e38b434e8cdf1a2634e47018e2f1a420bf46788ec11f023f1c6198e7b0d460d241a581711e5e040407d907f1f42376c71f86311a3230ac00a8cdd0d2d3cbe34c90171a423f1c351834b1f0212a467886b91e5e34648a28e0b0cfa15d45938fd69d833e6466f8e0319e234e476c8ec10d3a3d7c09488a31c5a36945a68ca91d563f644cb88010d32405c35089390302062c7198bfd0d561ae46cb85f3200a1ab48c48c651c79401635c85f30bda179c35690051c7a17f43408e4897fb257c7cc8d391e86234c59e8c9f125e355c6ae911d1962349478c869d0d4644544648d63125635546b38e2713be3c1c84b8f151c0633c46898b1f0d722bcc80b85f30bda179c3568a13200a2ff468590a320062a148aa82ad1c7a276457290cb13ca27bc777900d21de282c44a8f1311563a1c8da89d519a627ac53c9049140e418c2d885b3050a3bcc7908c591e523c5c6238a891d323c0475391c7196a28048458e71210220ac8748c15183211641d190d69d83337c80b86991b2e3e6469c8ec1190d38b680b86991c5a365c34e8451190e45a2716cda50d3a38b47a781731c093d3e7cc8af31db23f647a783331e8632c4194830105fe34847168ac511a61a747af812911461ae47ff8b1f1b4a2d346548eab132e200434c90170d46257c80f91151c663dcc58d8b3d127224bc4648d251aae358c78c8d5d125644746aa8d671c4e277c7838cdf1716380c8658cf121de22544558e87236a3f342f685e7200a3f3c5428ce91a6e2ce459880891fe203b46c54fcf9a1609343554f4fa2d21a72716c69d22d238b43518da51e9e0d2c67881810d423b647ec8eab0d32405c17e82ff06020cbc1998f811cf6382e69086990d461a742f98ddb0d5a38fc5b98cdd0d2e01447054f4f9c0a1a72716cda50d323e6480b8e2d0d42407c25281751f02349a716ced90d3a3d7c09488a31fb21ae46d28b4d1d5606040c58e2d1e9e3f3c355824719be17cc6cd86ad03aa01446e59125015d3f3e34e8ed91ebe32a4678901719be17cc8b485ed0bce1ab417e832f066640140288c2d1a1602bc5b98fcf170e0d1c6e58e07216600740894e399a16376a7a7ce050d3938b634e8e051db2265c4af869d202e1a5c22c86991f323d7c66f8e2f1c5a24e446991151c662cf44648d6322d23d0c4958d551ace389c57983331b2e34847a48c3306520bf42f986ad1a26179c2f686b91ffe2c7c654880119e240147a78c55009a38e44ec824d12be445458d8e33167a23246b1893112563c3c6ae911d1dda3bc478c8d551ace389c4ef8f070d2e2b1435589e50726342c4f78e4f150a14ac8988e7d23a634da7a7c6ad202e1a5c22c86991b2e02bc7a783a31f5a362c7038bb31e82372c37a86ab0726445a7d6c6ad16de2cac6068fad170e02047a08dcb1f861bd46464d139f3209d46894b8b9f3209a45c54c65860234843408c8717923e6c6328ddca24b) (q (ReplayFast.packedGroup 6 0x45f635a8d970d3e0c2c69086af1ae61a5c8be8fe118ba40246dd91a517c21aac2bd8c0f036e30a41368217055e00ec6b68d4116763b0a5f3ccb9189537de34c8f4d1bee2f9c88950138d3a32e48094d7fa28e1a9285ecd671e16258479290bd124d437e3108e24a05f2044407908d01321a8a665cd21060231ea7a9cc5d1ea5439625290e51d3d3ad675a869e9b4740b483b8da31d612efe62f8d64a243331c7e491209d03365c8124f8b94f209fc53b50079aa6401c35c4fdda21239828c6d18d0d4142f677d8cbe9c3b44f478d5147a1e61a7435785f30d5a17c466f91710d3a1abc35a91471c3a17c435b8d7d0d061ae434f86a10be61ab413690bd090e3f7470250bd8d6a451c69090eb0d3138763578e1d0d323ee434886830d6a1ae41898fbe9fdb2cf46528cad112a22ac4658d63125635547858e27193e24bc7768d571e1a3c64784911d192a284c3569075189e47148da89611e3a42347f64e1d9c3a1aac34e86af0be61ab42f886b7217a1a648798fb90d6a1a0c7c5869f1b2e34c4690919f1d022efc34b4e1d8d5e1a7434c8e1d1f721a4434186b50d72451c189869f18f6332c6908ed4a33327946528cad2186327c4978cb11de23c646ab8d5d223a325444a86ab20c2311c84588ad1196358c4958d551ace389c89891989f2f321c8cf848d1d8d3fb6623908aa2433c0489051978d3e11646f38f469deb3bd4469869d1df647044938f251e3e46d44ed91d51e2e3a647538cb51dee2fec8114c9da11632725dfcc330d721a6470e9025177e1a846988313232e0bfc6df8c971fd92efe1368f4722b21ae45df84d10d463e5c1a1902f179e399486f8d7f05de0bc46d28e6d1b5246b460880bf1646045c08a811b006a0c9c89d8ce2a1e71a648798fb89f17451c35a86910d5d3c9e19f8e02a24344847934c63837e318a820d03d2081332e6658f8aa017311c8458cb51d4e3a6478a8f17227a47545038cc5209243a48414ebf850a42da78dca01238e3c045448f2718863bbc58f91e11aa63c6a6becfb90d313fe635c82831ff131be720908a9ba317c434e4cf199e2374435b4cef8bfa33ba6f0c6b722f637828e6c6a31b9a47328c0c18d1b4935c63128f771f561ae2731d03d0d2d38d65e68e349e6b3cd47314d659e6a35946b84e2b9c5635c2869d0d31ae1320679a8c809b5736ac6b84f999f3246028a1cf35228541de7cc9076a0a341446b84e6b9cd635c2765cecb1ae13f9e7f38d709fa73f4c6b84edf9f323b7a6eccf991bb13ed67da8d70a227444c6b84f959f323e5260ccc191ae1463e8c78d7099af35c479a8cd697af2f5c6b84c4b9f32312a6afcf991abd416682c8d70a3b33e648ec4e3b9f3238ea8b9cd711e6a45ca830d0611ae146fe79a91be98773cd461d51379e6a44da74ecf351d39330e79a8cc2a1173cd48454cab9e6a32aa656cf35195932be79a8caea3cf3cd48f34eaf9d5e35c28c5cf992315397e72f8d70a16342c46b84f319f323cc28c9d1931ae1374e6e98d70a29b3e648a64d859b0a35c28b1d1631ae145767cc915c9be737cc6b84bb9977235c269fcd3f1ae139a67348d70a207440c6b84f779eee35c281bd0371ae142de85b8d709ac33e646b050d99f32436286ed0dd1ae13d567cc8f54a11b42346b8505d9f324172835d06b1ae141067cc9040a07f40fc6b8502d9f3240b2814d0291ae1420e79a90829e073cd47814ef79e6a3bda77acf351de93a6e79a8e9a9d8f3e647634c7b98f635c2756cead1ae13ac67588d709bdf37bc6b84d919f3236426c3cd871ae142ae1d08d7098f30e7c6b84f899f323e2268ecd1d1ae13dc67cc8f7099730ea46b84da38b3a35c25a2c5971ae138b62c88d7098e316546b8503d874635c280ec42b1ae13f861e48d70a2cf10c46b84b99885e35c2895c71b1ae145f61dd8d709ae70f146b84de787a635c27d7cf991f5d385e2048d70988b100c6b84fe387fa35c2601c4111ae132f62028d709b9b101c6b8510b87fe35c26ebcf991bad3d5e7cc8f569a7b3e647aa4f539f323d4a67accf50d3d46166b88f990d6e2f648c24dffa1da365c180869ea1e343c46b8516b8be61a727eccbcd1fb132fe8e08cbf11aa445465a4fb99f721a7c8b591470d6945ae7dc869f228e35c47dc869f085e45ac357849f0a4a37fc69e857d0d5615ec768910b1a42373465e86b706160c2434e85f30d5a09b410b82af1c0a300c7f18c450d72385c6f34c458d421a7c708812f1c0e31f25cfc359173d32f635785f10d39442e35791790d392d0e3508b43221534f67dc869f1a7a451c35a4d3d9f721a7c8a3916b1a7a176c3574d3d8d3a36ec69091a70d5d45ae34e910f1ae245ac34e842f217a149469e8cbd188a1ad47dc86b71ae644a4357917d1a423eec804912aa2fb35c46ff8da50d6e10bc87691bb22fa3ccc69c8d27021e045c5cc8b911fc6459a894c69f1c1e322c76e8c5d19f63d326b9cf991ae21a742178fb90d3e034c34b83c50d5e35cc35690bd0a4a44a46a28cdf0d6e45ac6ff8c4522e23d1473f8c1702863f828b5cf991ae21a7421790bd0a4a37fc62286b51f721a7c2b8857522d6456406980d50d2e0f1489483a320ee351480e8f59207a1abc6bd85ed02863dba8b5cd71188a1ad42be86ab0d3a45ac35b8c7119f2337c7564c719f3235c48b586b71f721a7c63883091a42) (ReplayFast.packedGroup 6 0x3b641808e011d2e3f1c6848ef49db31abc76c86a3208a1ae468e86ad162a0d0c34e826d1c09441617783491c054116614869f0d3a451c3528ed90d46411469086b5162a0c2435785e70bda1a6472e8fc1195a441444a830b219620046238d2919d617c4579867d19be0604095896115c6247c68e86ad17aa2f741368e651b4a380c8068d090692381c810907b150a38b4682857b1fe616e463e860d1b9d41ee8a3899711a61a7446291c1124e39747e08cad0bda179c88290c31192358c4958f111ace389c6588b1b125e3bc478c8f0f1aba447478386b50cfa2f745ea900720123fac35589e71bb6308c83d8c111d36406475389d91e4646da810c6b5162a1a7c069902118da3b3c88f86aaa08b34743568cdf0d3a41148b8512b8c4217f471250458be21aba76cced916293dc634f8ce71c1e317436a8e631ee13b6668e86ad1db21ae48228699225631c466f9170a257194c6e68bd517b244ac87690d8a2571a7c8a386a50d3a34248b7912b1f8e47348218f7119ea339c81e86d50d2d41168a386a51db21ae4329869d1b9a1ad48228d0922de3f1c7c8847d0d5e17b482750458d3e1a748228bd917aa43645f589fd18e22bcc5ee8e3b150a451c4cb891f11a6445458d892f196231244af8ef11e3230a418590cb1a423b6435c8ae30d6a34745098e5d1f8232b48038e33218622544648d63100224ac6238f0f1a523574462911d23823c1c4938f111ace389c357900d0cfa3bfc8da8f1f1d0e46fc49c90e3114541168228cc11c3e1a5a822c69f1db21ae4329869d1b9a1ad468e86ad0286411434c86af22fa3434833517d8d6a1abc33e917c9983317434f80d31915312634f812b1c3e1a6434b8c4901a63252624c69f228e265c48f88d30d3a445458d892f196239747e08cad18520c2c8658801188e32ac6248d29119633044958f0f1e1a3c6446291c1124e3c44784911d1e0e3b6435c86531b9a2b8c35a8d1d14262f745ea900717b243648ec8e3b1bae31c45f58a8515e627f473088a31c6646fc84586af201a3c2c7138eff236a3c7449c850d239d3986356826d0d6a37543558cdf1d593b6634f91471a3a1ab476c812b1cc2342434c8e1f0d2e2c541368db919be39926dcc69f17aa2f6463890d901a63252730cfc70d493b6634e8c3f0d3e451c8488d091c3e1a5c0698ed89e4f0bbc7934e1f8d3a373483b86989deb317436a8ef49db33b6434e9147212234246e68c5d1bae122470f4ed99db21a7c8a390911a12387c6e68c8b1a9e2f3409690431a420c2473086670cda36e434e86af217641726dcc6b50d3a0cfc6088c2d1a2e34346e34e6198521a7c6a78e61063e0c24645812d0d3a387c23b8db9067e30446168ddb0d5d36e68a38db90d493b668a3869d2122342470f8dcd17da12247ab4e1f9c3e33c432686b71a3a1ab41368cdf1c05387e34f9147132e247c469869d222a2c6c4978cb112be3bc478c86a5031a373457186b51a3a284c3568e5d1f8232b46148bd517b22f747c88e1f208a3e4c49c8d571aba44747838ed90d6e2bcc8488bdf22de2ca47c18cf519160c2c1848c5d2196436471d915d1bae20045f58a85207a311c4fe80b70d2e32ac6948d231fba01c462488cb1d0e3304800831f236a24ac5a58db31aaa2dbc5bc8d6723de27347138ac5042e084c4ec89d5212e3f3435589e518be27ac5048a051baa3c4c77988a31c6646347818ee11e353e0e34f91470d4a063434e8bdf195245647ac903d01a61a5a76cd10f0d39405e81e8bcaa193451c0c08f649a3b451c3528bd917ba347434e8cb921922f2c3518f991a123f1a5e5cdcd1ee1432686486a30d3235cc6cb86970d3e04ac0698c94a1931a745f386989aa30c1c6a84ec197aa2f646848ec097cf37345f34e4b97aa2f6486c4ec18d32365c86c4fdd9fba1a7a6dcc6b9031a36e2866c69f06024332694c8ad1c66422a5f3ccb917b22f7468e8bd517ce44ac7b8518386021ad27edc21719412e666848b991ebd2f7e8a38f6497eb425c8a3899711a61a7478e91b513b63f345fa91d52046359274fc4a708923a7a8b6d16f09be3ce25ddc2a3227e325c650513b99f634528d6c8c91ac5321e67f86371da92ef635c86af0cfa19ec3408ae515e62a145de4c5198a21a7435791ab22f12f865f78dd6a34b3b448d28be1190e386c3574ec3a34a3b445f08c871c361aba890cfcb22413b9668a8ee51ec1321e357869d08a21adc66f916b0d5a1a646cb8c8722e12f868d286b50bb61aba8d2d1a50d5d300e6018f90a34b1a742f886990d6e332c8bc4e1b8d6a185c3438dba96772cec5978d6c9e7b1aac1268f3ca2ef378c6da91eea3431a940c68f64a2ff41fc8bf91a119d12c5658a869c992b31746cb8c8a9e0f3c1c64a917713b9334e7588dd697eb2fd46694c518d3a2c5688786b69eff15f47bf4b21852e338a61fd10f0d6d3bd67318dd6a0f342dc84b905520f23bd26dbccf7089217f46db5135a26a30fa64ecd551e2224dc4948e3319392d4677091e718853cf635582d7204d2ea65d48f3d16a21a5c7c38b210d76003458a907f02252e062ec86ab1c861ab481381b70076090c69680ed1e7a44245c08c51016e32227eac6ab007606dc0698217231a1a9409381290d42409c6a080fb1bca31f46b7814502562c647ea8f5d0d4602dc35d8b53055e2eb46a2826d1c35))) (q (q (ReplayFast.packedGroup 6 0x46bc4558d291512228c6238ca319961fa43f58ef31f1a0f7450289e5220d2fa63578be91c5a2f3c4cb90cd165206846c686b9163e35fc35a8ae51a1244546e68ed91a3a1ab472e8fc1195a2f745ea900718521a0433d8a850d6e2bcc5ff80b71d82314477786991002374c48e907717c237846588e33024e430c44a88d3201a2d54464892f1ac624ac7878f0d1e323aa44f28dc5114622ac4628cdf0bda12346ed91c1178e39fc75a90a3124e432c7a4893919363c448df8c4718663c247858fed2116427c88e8e271b2a2fd26e2c6b50216332c8d28dc49d53315434b86ad04da1ad410b824d1d5200ec75681b7055e404466582ef21662ea25f4cd7f0d6a43346848ed91ba636ac5f04e2d8d5e17b45e78997219a363435c86531afe1ad45728d091db234745098c2917aa2f647608c51100235146e98e2d18e22fa45f5891d230a2f845428af313fa38cc469900d1bc2363c7108e2319be257c49c8ead178e432c8cc4de1895a11247a48d211bc1388635c8d8f1c42337c24684ef19b135fe8668d8d1db235fc7608c511ba62fb45f48c411c3e1abc8958dda9c3f1a6470f86ab1db235fc58a8d1d0d5a09b48d08dd9962a1abc2ec9071182d46868a391a09c3f3b648668d091b1a2c5470f86971a3a1ab40db8dcd04da085c6e98cdf1bb143368668d8d1db2347435690170d56085c7398f9f1afe2c5413682a7049230a45b48c0d1c7a314434c8d971f7231047cd91a9211e44fc7618cf117da195c6b58de71796304c177869718aa30b40db803b18ad3b0e68e86ad1db2363480b86ab1ce643346288f9f1afe2c5471e821704da0a9c1248c2916d23034761869923523ee4847913f12be234c4cb8d971f3631048878af31c66432c45188010556247454291151b9a2f745ea90071f263ad449c917315c6337c3578d6b158a40346bc837316f93e4e25f84871f2544fe6cb8f9b188237348758b9d1d5e44fc602919722b2304c68b86970cae3e440db803b1d5636b46b48dbe9f3f405c35590cd1a3a1ab435a8e3d1629405e7398699202e1ad47cf89e5219a34743568e3d162939ce8a386a49f3f3e7c8a386a49f3f3e7c0c68da49cf3063435a8d1d0d5a30a473c8e731ca245fa7cfc6af0d323e7c6c686b90ca6405c35a8ae51db24334628891d19622a1488a8dcd1a3a284c3568e5d1f8232b45ea8bdd18321a0c33d8e33132e1adc57990c3112a234c136908f16aa23244af8d49125e358c778893912563c646ab8d551aba359c88e8e271e0e30c48068bbd236a3a1c45588a308a246946de91451b8a321c08590db1a312ef66cb8bdd17aa401c7e68bbd23a227f44fd8beb18a640747254c3188ea143c7c84f9fa02e1ad45728fb91f3e36348668ed91d86265c628891d222a39747e08cad114632cc5aa892f11a623246b1892b1e1e30a412590cb1002311c71988951a5223148458cbf193a3c2488e8927196a3a9c7918f0b1c4e425c6588f0d18623c1c35c8653150a37345ee8bd5200e443c579908f12be352478f8939236a3a644ed8f1723aa40327cfcb1517ba2f5435c90cd202e34743568d071f3e3ee46c686531db22f6413682a70d5e36d4712908f1ef617f46c784ad22c538966f18e2519fe338280bced918a2365c6c68c411f36405c0c68da49aff35fc88786b6a02f363480b8d7f219a3474356826d1b9a1ae43298f6703023aac7c8847d20061aba7b3c6b917aa2f747b38db50d5e0aac3068ddb1f3e437a866cd8d1b9a3b6471690cd0d31405e88786b69bcf379c80b4f679ece37726bfcd8d1db22f545ec8bdd0d32365c6bf91671c7535fe6bf91471db231446c686991b2e3474356826d1a760bbc17886af1c0e19f435c818d23d6465c8758b9d1d5e1a5c8ac903323463b442be91a9216a3bf435590271a1202fc36c8c9117c2315488851eb9a4234c269dced91a3a1ab41368d3b228e47ac6a890e70d71354633e86aea3d71a6468e86ad04da3b646cb8d0917c23ab4355857d1afe36347608c7118a2465c34b8eaf173a2f548b88e030d5e19f435c8c77067e468c63f91eb1c0e2d7c5b381bd1aa135fe8a386a49b1b36348a386a4a25744ac35c4d8d9b1a1aac34c8ed90d4635fc35a8b150afa365c8a381811a3a1ab41368f5d1eca342481286af0bb2386c8cf86b91a2a19f469090711a4d467e68e86ad04da3b646cb83431cca463c59f82ef1a42467c70391a309b6377a6c6ced90d32365c35181811b1a461c5f04d8d9a1236928c3cd1d0d5a2c541368cdf1d59315e8598c5697c32f8469e51118d5a085c0db8d012222461c7c34ff79fee00fc35550cd9b2e459c7c44d7f8d4635fc86491470d492ffe35b826d05e22ffa6bfced90d4635fc86686991b2e314468e86ad179e423c6848cdf22e234846c68bef1bae12348754d8d8d323b646cb8c511a7a12346c650cd8be21aba8f6d19323d930fe7c084db1d013f9609e813b181a33a483f8fe49db33b6461f869c9db33b6434f91470d4a1a7418090cd0d4637343578dff0ca63dc45e6904322de38ba7b8c69d1ee235146bd4e2f8d46373466f8e2f20b937fe34f8ed90d5e0c0434e8dff1a8a35ea6ffd0cd0d463b648a386b92126342434c8bd917aa37fc86c4e2f9a8a31c471750cd9db21a7c18091470d4a1a748668fc71d2e1a5c6848c5d207a3bd45f78d3c9deb1a7c34e91470d4a) (ReplayFast.packedGroup 6 0x2dc48cd86ab042e1a642bd8b3b055d2dc634b80d3162a09b47688c5d00e201ec34c857b0afa46a43558be7204e3cf468480bf016e085c0db803b1a960abc8f78d410d722dc45a9867d1d9e30346e386a1170633fc8ab8c691c0e379463e8d8b03122c6435d804b00223e1a634c26d05de31a434e918b1c05455e0a2812d22ae379259dc69701a62c5484c919b0d5600ec59d81b72219466e2be8698a21b2c5434b80d318a2353c185909904da3b4410b803b054e35b434c8d09221a466c5a4869d204e35046f28fd516e20bbc3518c0d19f63cb27eac69701a6314458a86ab042e09b41578f3d17ce06dc7ea86b91c2a42647528cd49fab1a5c06991470cfa3b3c6e386a119fe3b247008fd51d892f9e7219026a34f0a0c70a8ea517e53a0e58a85d10c56337c2f885f322f21ab4180826d189a3fac7b086b9235215d48868e651a121aac3518ead19a5439e81e91471ebe40d487386af195217b48568e831a42469a741c6a10d6a18ac2e88c4d1d063d8425a91a90aea1ab45f38c0e9d071a8462686b50ba218ac8348f611d0646a42ba912d07ae312c35650ada07a42b281fcbe91c6e40fc7a95123a2461a7a856cc0b0896376a84ec6af0d323abc8a386a50d3e1a8476c8d311b2e31dc84e8d092159427633e87290d323abc3508b9d0d3e365c84e863906260bfc7958c971b41427634c8eaf0d422fa434f8b9d1866365c84e8ed31aea303c77291a3184a4672856c6991d5e451c87386a09bb315c46ba4da399f61ab289dd13b1e9933ee5f3911322992f9634c8df517ca390c67d81151e96056c64a4cbb8d3235cc65d8da2a31331348894d61a07a3582866c3011a4230228a6ccb922993636357910d0bb234841808dba9db31a7435785f31db2363416b86ab1c861a7422c8697219a34248c491ed0d321ab41368dd9215936366c691590d3a116434b90cd1a1246248f68699021e3efc3568cf304da37627dfc6af0be61a72679c69d08b23b6434b8f3d0d5946268668d090d32365c34e917b15ca451c4cb918912be36344518e33167a234c64f869d0d4644544648d63126242347e08cad112a22ac46291c1125a3c3c6ae911d19e6433468486991b2e200422d844917d23efc35589e51ec632e4798918b229a354c6288a8515e62f4c8de90f7123a3cd47148c4713ba24e48458c9d13e63a1c65a90bd187246d47538fcd13aa3a6450589eb1e2e281c7908cc91f963b5c7e48cc71dde3c047518e7515122a1c6c4911b18793d8e7b190cd1a121a646cb8cf31bf93d8e8c486a31db21a6434e86af1ec6390c85680fb19063e046bd50ad9b1a456476c86af0d5a43340c6869d08b21a5c22d8117215a30bc19f82ef1b6e378c6da8e1903e2079c05f80b71bd13d8e6c691591db20c4c8668d090d32365c34e8f6302260bf4703833f22913efe76c83131f7d46268668d090d32365c34e83432293123460b8d451a7933ce76c8313219a342434c8d970d3a33cc8a491ab23120d0c8bd8c16a3131a6418991491a423b446848d9717d21a8c6ba91890d5643c42468dd69aeb365c2ba8d749db3433468486991b2e363434e84590d2e45645f486b523da3b647688cf30afa15ec2ba86ab181e314405f80b722f6324468e86a3213a3ac469086171b22375c3568c55036e39447c39111024e2d1a68ec57b0afa1aac7688d9722f63244628869723da451c77e8d1d173a3b1c62a8cb9222134766908617231d3b6634e84490d5e179c8d38d211a5543368a390e69b5b36b459d8d6d166636ca6c6c4510d392fa65f4869c9aff1a745f4cbe9228e1a925f4c6af17d235fc35a8ae51b1a433468491151db234745098e5d1f8232b46148bd517b22f7434c8d971c76461486c915d150a451c6388beb18a2265c57989fd100224746588fb11a42332c17f8eaf1146432c49c8e331966311c74788952116234c5aa88c91a523ffc77d8cb5197e24bc6b18ea7125a249c6ab8f231d3232747868f0b1e3a3c2478c8e27236a447484b8fcd13b63c1c78a8a09140a3c4c7798fe512be3c5c5628e1c9fcb1ad417f82fd0626063468e86ad1852399417790f91fca433a747d0cd1a12363476c86991b2e46146bf86b51f622f645ea8c511a423abc86c8c7115e645745f48313031a2b946148e751dde3a3c7fc8b3721f13ec68668bd91a1236345ea8ed90d32365c86c8c711afe1ad45f48313031a34743568c291f62394476a8f630d5633a41698e791c0e41fc74083e3028205aa747c95f1db22f648668d091b1a2f545ee8d971c76314448e8cb1100243645f589fd230a451c4cb8a851afe1ad45f48313222a34745098e5d1f8232b48038c291a42332c17f8eaf1146432c49c8e331f7e32cc6238d25112a422c46989e516aa23246948f191df632d465f8e87125e358c753892d124e46d46ab8f231d3232746ae8f0b1e2e4474713913d1e0e3a3c84b8fcd13b6281c5048cc9196d2fa634c8be91b1a1ae43298d7f0d6a2b948668d091b9a3b645ea8bd91b2e43645f090c918e235246188af3127240346d590cd1a12363476c8d97230a451c4cb895f17b22f545ee8e3b18a224746588d251e32200486c8beb13fa2f848558c79150a35fc35a91151a3a284c72e8fc1195a401c71990c3112a234c5aa88c9125e358c6ab892b1aba355488e8d671e0e389c69190971dfe28248da8f131d0e)) (q (ReplayFast.packedGroup 6 0x2b146a98ed117d238cc0c6812d112a3b8445588c52382249c8df8f1f236a46f467d91130d5a42d479391bb1a62381c7998d2d1b7546f67e08cad196623246b1891f125638cc44a88ab118a47044938f111ace389c4ed8b1b12623c3c6ae911d212e34847768ef11e323c1c57186b5237a31346238939211632d47538e991e2e47546218eef1cea19f431190cc9a631a84097812d1a622d7c1848ef8a02b40546b780fb18c52d7e343867d1a623c9c64b8b5f061246ca85ac2a3150a1ad435790f3228e1a9405f82a1053a34246b888010d32265c7fd895f222a234c58d9195114642347e08cad196623246b1893118a2247c4958f0f1aba447477e90b51aa63b446268e5b19a2311c3128cab190223148e08c9d1ace389c8738cbb18aa40f434b8d6d0d0e36ec6cc8e430d56092401d8f85177606840874d6da07a315435a86251cea1a6472d8a130d5a20045718ac515e63c9c77791e71cd23ce47998c5d222635b48f48d7f1692413449b8b50a3cf40f434c8e5b14261ab44008ac50d5e138c2708937111a479c6218abd1576180c3028d849fc31ad48a3899712be44544698b1b211a3f046568cb31192358c498892b1e1e357488e88010d32396c6238cab190223148e08c9d1ace389c84b86251cea284c3568a851dda3bc478c8f070d4a3bf45718ac51fc23ac48288dd71eae35fc6af90ed17d624dc5798f27061227f47438eef209a450c50491b523ce2c9478989db177e32da65dc6b50d5e43cc8a389971ff6257c88a8801211a1a6472d8c4711a646544518fc1195a32cc4648d630d4a314448f892b1956320446291c1193a359c7138ed119a2189473a8c4d05462a1405f8d091dfa42d45718ac51aa632ec7f08eb120a23d5c5f685ed1eed3f864af9115163642347e08cad196623246b1893112563c3c6ae911d212e200434c8e5b188e32ac6408a130d5a2a1456286af1fc23e545dc8f391bae2bcc27184e11dde24dc4468e872116479c8da8cb518863f347538abd1576282c74c860305f218147898f1718be361c89e90831832281c4f38ed69977451c4cb895f222a200434c8e5b11a6228c3128e750d5a35cc83b8cbb21a63ce47588af30d56138c2708c251dde352c49b888d22e6310c2f691f2a1cf050c8bc4d7190021a6435a86af21e6451c3528c51123e3fec4af899711a644548ca88a315c62b146a98ed11ae2034c06a80cd0d2e3b8481e8d7321ce3424151829d17c22a148b586ad2096396c65d90d31c52334479c8af31e4e309431284e3209a39d449b91732071412e350818d209617c47934d718d321abc8798c511da2325484c8e0f1ae21a8449b8c4d19a2429487386971c2a45ac35a86af21e6451c35291951ebe04a434c8c5121ce265c4698ffb123e42347e08cad1002396c6238cab19023a1c8da8ed119a2189473a862b22da0c2477e90b512be44544518ac50d5a09b464490a722ce36ec67285d722be3812644cb1b1f8232b465988c91ac624c44958f0f1aba44746aa8d671c4e425c7e68a0b14263c4c356826d15c61ad46a98a8519120aac35589e50426366462f868715e63c9c777904d23ce3c0c84190faa14b465434c8c950d6a1abc87991470d4a314470790a5132e3fec4af911511a62c6c451908d1f8232b465988c91ac624c448f892b1e1e357488e8d551ace389c84b88011cb6311c6558c811d0e46d47e68a0b13b6189473a83091dda3bc478c8f07216a2b8c6a98ed11a120a8c05f91bb0342453479c8a851e66045c89486ad1426138473386871e26223477f8af3211637ec77750a58d6a1abc8a38ffb0d4a18ac768916d1eba342414b8f391d26136467885ed214935c635790f3228e1a946288e0f06124264768818d1c26424414b8d710d2e17b4856908716de33fc6684b6f96c22dbc5d68b2b1c0e05aa843c6b50cfa415a6b8c6b50d5e43cc8a386a518a2424405f82a1053a0a5c1518d09031a383c184909916c21a6464a8efd00e235c4356908718aa375c70b8b6d16de19f46c686ab19420d047024b6d9da233fc5b69109068243347d4868703f646426b8c5f30d5d421e03886b50d5e451c352818d06122d847688b81210e2dbc67f8cd096df325c5d68c0d1c0e2dbc0b55087a10e1ad27fdc6af228e0d0c7d5829d1c0943ce35a86af0d460d0c8798fab053a38128cac6b50d5e3b442ed91470d4a46546688d1519fe3fec35181850686338c14b8faa9ff73b4435791a50d3e451c35286b5232a334467f85db1a2a125c7fd86a117d242440c68d09052e0a741508ebb1ae23b945d686991bee338c7ce869716be0c241cc8ff706ae467489186ab1c3230445d786ad036e2e546994ffb8d5e3b448ca8ffb1642111c6ed4b218d6a1abc24b8ed1232a3fec80986ad04da33442ed8b211816337c75691d70d552c862f686aea3af1a641cc91d71cd146563578d2122f135c635a8d71234a451c35291951da2342475d869716421aac121908496431a648768dd4994309246504d718be21aba7bbccff0d4a3ddc6b8818506862c82832c26520c94676350869f1da204b40688bf3192a2db48ce512399f6404c6138c2d2136304284ed09d21d53ed634f8fb522461a845f486991bb21a7a59dc69f162a1a646cb90eb1792427435c8fe91bb538ae34f8b151c56112484e86b91fd2376a8cdcec91b492dc658a826d1da2) (ReplayFast.packedGroup 6 0x1a8409586af162a342434c91532312344433e902301a61a5c5fa8d73207a333a811cb150d42408c0958d090d32325488790cd19f2333a866d1e10d5e2c5462886a11c020c240958699192a06045f48e651756381c63e8cff219a15d48ba8dc91b82370a811d10f21fd462614a8bf49a23478435186a10256454c0c083431b5231446718f6b063e344471b8b7f17e9322e09a807119153a4e8f08b15068606147cd857d21a6334434b8e931fd3384470a81352131434e2be90d2a0d31abc834867d0d722c547f485f30d593fa6351826d17e941a635786990d463fcc5428f9b189a396c58a8d0911a62b8c83490090d563fa435c86251d9e46246688e430bae3b442ba90231926033406a80d3190a462c830900d221e2bca830cdf912c2340c4009061188e234c4518ca5195a32cc4648d63125632ac45588c51f32359c71391c1124e46fc78f91b51f9a1a5c6588c9f125e3bc478c8f0f1aba447478389e70d56364c8988cd69b2709b44f386ab0616364c7668f3305de37c46089007203247428c5cdf912c2340c4518801194a32b46598c9f125e408c4648d6312563c3c6ae911d20c2311c65588ab118a3e646b38e27212e470449391bf1e3e46d47e68a0b13b632c47788f191e0e3c5435786b91ffe279c3558a851a121ab4508918b1e262bcc8068fef04d60c2c7a28d27174e304480c8b4f1e6a329c53b900718260a647b44fef9bf2340c65888a3194a32b46598c9f125e3bc478c88c91ac624ac7878d5d223a3c1c83091311fde46b2649cdf91a0632c44b086af162a234c45188010d32396c6528cad1966327c4978ef11e323e6c8348fe90d723b3c2eb90231192358c4958f0f1aba44747838c4d0c4a33442ba9061188e1a8c65588ab118a3e646b38e27212e3c548e0892720121aac8c48b1f13ce3fcc5428c511a122b8c5628c931c1e0c241858c85226246fc78f91b51f9a276c65786ad1422462c579900d1dde3c148e88eff1fde3cdc80c8c0f184630846088d5b181932be6fc86990d5e3e6c35c862519a215d48988c4d20c23b447678e432012279c3558a851cb6200468188d315c6228c8138e7715e6403466bccd7195e24dc6108be91fe9324e6fc89611a06234c45188011cb632946568cb3193e24bc4648d6312563c3c6ae911d0aea418462386a3195622ac4628f991ace389c84b8cb11de23c6478391c1124e3b4472190290d5e175c35c89e70d563e6c6288d0915c62f34099812b026a24dc7928f1f236a276c6498c3b0d5a352c642908b196a3a9c74c8f1723aa40345798edf17c63de479990471a5930ee6fc89611a06228c65988c91ac624ac3518cab115623147cc8d671c4e47044938f251e3e46d47e68cb1193e24bc7788f191e1e357488e8f0723162bcc80691d118764064508826d1a9644146084c939a1229dc803904905320f5c1858dc31a9e3ccc64951898d5e3e6c34c8ecf0bae18946688b151ae643b48c48fd307d61a5c1848be901a632546968bcd1d113fa658a86a31fd20a545fa4fe98d5e2c543518d710d323e6c8048ff30d5e1aac77185f30d593b8e1368217055d3fce8f08b151f361a3c14d8ff31dc61ae476483431d2546b66078c21195d42b62f690ac97eb0d0c60b4c1b9836422c56288a317ea310a784cc9f125e355c6ae8f0912c2355488a91ad12552fc66ae8f0912c244545f84d03923e314448e514f8d3e179c8a78dda97e323147cc4df9a28e265a8f0d1470d492f5e5f48f3b0d313e6678891db124d3a1634f8d971d0a3e62881c69f0d3a40f483b910308b213c48544bdb97b62f5a6becf09223942a634e871d1eb134f62468d3c9f371a7458a8f9b0d3e0c048bc86ae999f35147aa4f8f8d2e3e3c6678f3321513e6e7cd8d2122f21aba7cdc6af1f361a943488d7c9f371a646288f9b0d463ed47154f9b98a2365c5e48f9b23c2451c7d5908f23361ae47ae867d1b1e37e45f88d031fd2376a8f0cc5123c2342434c8d9718f62e748758bc91866116434b91ed18ee2cec33e86a3231e377259dcfb51675377634c8c511b2e3e6c6c78d0908b21a5c8f69159162a45ec6ee8df903023b240d08bf11a063f5c0878e0d1a4d377634c8c511b2e3e6c58a84590d2e451c7b28e131bba17cc8a486110d5a41c479e518f8d3231446cb91e11a122c548bd909d0d46337c7324c77a1d6456458a917b18f61ae484e8c770d4639948c78b9306620cac7e88112a3c317c4357512197f6428c84589d5196a27ac7538a071d32332478b8f212242310c7778e7523c21a047378a85226943ce8798699206a1a7c6cb8ffb1a420bf4197832921261a847c08c331a3e451c34c8eaf0d460d0c34f8d97234a3b443528fab18ee454c684829706fa414c6a15093a1e63fec12686ab0d3240d434f9147212643e46848c3ea1f343cc7fd83290d5e09143529093031a0a7466f85f11c0a464419f90f89ff745e43575035a1e61abc18091789ae343cc357833322f143ce35790f31ae21ad434c909d1a4245e26b8c6af22f21ad435791470d4a35c48c086a1206a3fec7688d210bce17b42f986ad04da3814678905b0c5633426b8d10f0d5e45e434c8d090d5e43cc6908d710d42313467d90b49ae31ad435790f3228e1a946908d7102860c2457982a3150a200434c829d1a123fec4af8c51123e46544cb908d1f8232b446991151146)))) (q (q (ReplayFast.packedGroup 6 0x445465988c91ac624ac6aa88c52382249c7928f0b1c4e2c6c4978cb11e1e3c3478c8f09223a3c1c34c8d0917a633ec3578b1522f619f482b80bf188a2d147f18a851a362792622c6af0d2e1c748564fe3a3c237e4451908d1f8232b46598d030c4a24e4784911d222a23246b1892b1aaa1a847198895115623148e089271e4a3c2c71390971f9a282c4ed8b1b125e32c47878f0d1e323c1c78a86991a122f4c67d8c250d5e2c548bd8f9b18a219f482b8801017e2d145428df520ee42b47f18c450926126c68d8e8b14ee29e47c582851fb9346e3568217036e346c82f82ef189e03b458e8ff0968b189467f86991a122f4c67d86ad0d5e2c548bd867d1f362d145e18f551a961aaa6facdf91426340c7e08cad196623246b1892b1aaa225445588c52382249c7928f0b1c4e425c7e68a0b1e26276c58d892f19623c3c7868f191e0e402c79d90559f1641525e1c6af168a15345e185b89c5341a46848b1522f63e6c6558e290d4237d466990410d2e2e0468a4c6398c60c245c891709a97478406986a11d5a352c01d82ef2296346c60881a123192e0635785d9170137d68f086af162a32ac33e8f9b20ae41a46848699184e188c6fa8f7f0bae345c6058697207a42b48548ca91c264564726865117c9302e35785d70d56390c684917b18a2034c01d8fdd0226043c6548b81181645e48a483091b4d2e068f08e4301a61aac01d811301d202fc3578c55197240a435682a105462e048584caba21e1abc2f9914723c241a43578b150d3232ac6b98d090d72427477e8e1722f640b46288d710d5a3c9c66f8f4522e239947018d9f0612442c857818d1c0e32a48568c2d1d0630448c68c6b025a0c7c8078b7aa217478483b910b1ae640f45f08b151f361a8462690d31fea33446b086ab0c5645b477190ad1682384a70bd0771c2e35cc3578b1522f61ae46b88f9b16b22d741a0827d1f5246448b586ad03f247bc7698d60a2d745ac3574cab8d3241a458a86b9213a34246558b71a3c21a64357857116e2368a655d14723c21a6483486af162a1ae484e869701a63e6c6288d0919a233fc65586a117d242bc0c68c971fba309c5ab828319f6444c5d686ad1b424052655d14723c237e43578b1520d21a6435c909d1f36314434b8cd119fe322c4af80d31dfa354c68188d3222a2c6c49788a3211a3f046568cb31192358c4958f0f100202fc05b8d091cb631343158c4719f632ac35688ab04da23145f891c1223a32746b38e27182e3eec87690731c1e45b48af8bf917ee34ac3478687150a35b47f04fbba28e47846fc8c1720d2445468186af162a234c451908d1f8232b465988c91ac624ac40086991cb6311c65588ab118a470464e86b9213a3e6c628869719a233fc645895f1ace389c58d892f1e1e2fc488e8d09189a33ec356826d01a63bf46b88d531cea02fc05b8ae306b62bcc7778fbb0d1e2a147f08d6d23ce325479c4fbb9f361a6435790091f76409a60bc6af162a1a648348d091f36313467d86ad04da305a72bc30b1cad322e8f080d30d7206141a18c8b192e338c1418e1106164212834d1e1017e02dc68486af162a3e6c34c86a320d21a7c6cb917b19ba2e748758ed30d2e30cc8ac91ed17921a847f98e850d5a3b3c35c8d7122a63b1c5e88cd09d8f1ab434b857d1d8e1aac62a8c91042e444408d8d009d9f3e6c33e8ecf1d1a31b47688be69793478468490690d3e1a6466e90eb22b2365c5e486af1f363b4c5ce86a3017e02dc8c48d1d0d723fac6ed4d1da3c230cc34c86af162a3e6c68e8cd1234613746395189a3c241a434f8699173a30cc6cb8d090d5e2c548bd86a323121a1c33e86b90686454c7328b3f1756381a8c4d1e10d5e2c54834869f0d3243ac6cb8bc91f363b6435c8feb1bb541a68a391e1162a1a8c05f8c5120d21a84762812b0302049c8c48b3d1b0638dc7008da91cda2d9c1848b23165a2d0c6d98cdb162e36c46089127176e2eac73b8e03053e41b45bf4b2da28e478459186af162a31443508e01061238dc5b38d830d7219f47628127030204ac05f80b70d3233fc7bf86ab165a1a5c01d8b3101f6381c6f49053176e39140e38b7f182d391635582151c8a0a5c60f4b2da3c21abc34c86b90cfa33fc7bf86ab16462cb435080bf016e3e6c5bb8d472002449c6068b31171200e400f86bb1f5e08540418fc5191e2e345d08c1e96633e6c6968dc696ef478459180bf016e381c6f49053176e2eac10a8e771c060a545bf8b77183d2cf68a391e11bf21abc8c486b90cfa340c658896120d224e46928f19162a234c45186a11c662cf4784911d1e0e1a8c762818102562fa44008f9b15c61a648ac80d501a6040407b910f0d2e31f46a3900115e635cc81e8cff201a2cc44078da9176a3f041a58ee7195a3cec5d08895188e27344558cc31196301c8ed892b124e35547928d671e3e389c8da90971f9a3c545059023181a2ccc64c8ef71d4e3a6478b913d1e42281c6648f7f13ce33148318a8514260a8c1528f8e9eff3e6c2ec8f7ea0471abc58a830b22f12cc68a391e10d32034c34b8d730d4641a4350812b03023b1407b90011a8e31f488780ff02022fa46288b151a122cc46889023181a309418590d11f66349c5b08b6506923b9c5d08d2f1ca615f47a55023962a1a8c1a58c169a2335141358def1f1146268f086a320d2) (q (ReplayFast.packedGroup 6 0x200472d8ca522822d544978d57166a232463d88a31b2e3d1c22d8c85112a22ac603892b1aaa470c84b8cb11a4a3c1c46286af1d3e35e47628cd11bfa32b458a89e5158a234c8e089271e4a3c7c8da8fcd13b6282c60c8d0922ce3eac5428b1f21c217cc6ed8af30d5a284c8068d371a0e3c4c8058ebf14f130666fc8cf7214e348434c903318a244843508eaf12c224dc6818f3b21721a746b391e518f6228c4008e5b194a365c7a3845b190a225445588c511a647044938f251e3e46d4654914116aa24bc6ab8b351d3e3e047628cad162a1aac3578c1913ca390c8bd8e8107c20f6c26c84d709a23a142f88d7b17ea381469e848d090e2bcc35c8d130b6e375c5f0900d1b1e2a146fa8f6d183a203c65e8ffca243451c8f08f3b214e33446908b150d561abc6b390b90d3a40cc34c8d9718a2432484780fb1a1245ec86e912118220d247024ec5a14e348434e903318a240da853c6af22f21a72655c80f1be9437634c8e8109b64372819c6af0d3e3cec8c191790d3935de3508e07022635dc8599057206535ee6bd8ddb1a42460c74f869e9e771a7434c8f3b195631ec8344f3b8d5e478434c8f3b0d3a41a48538ec50bb641bc7cd8dbb0d7233fc764919b0af615d41a18ce3052a374459f90ff1fcd3b168a391e10d423b14095810901fa040c3578c7319fe2cc2853d14723c21a6434e8f3b20d2429c6ac86a1127238cc0c08ec50256423c876810901fa040c64a8d0906160c243578c731a5a37546c0867d19fe39ac7b0857118b935668a391e1214e1a6434e8f3b20d231446ac830b061233f47ae8d090d5e19f43438fe70aea39ac75d8cff19161a5a7f3d1470d323cec34e90691eca1abc07e8109020634b47f3810b1eba342435c8e931ae240a41a18e5518a2317449b903f1a8a38127f3c5710c5a3d8262eccf7228e279c355869d1e7641a47b2810b0d7235c48148e7515e63bbc1a186af158a3d7468488d318ba334c7f38da920d63e246a28e049fcf33dc6fc89611fce39d45798eef0d720d0c6a98a851a0604cc09a8ee11c22310c7718b9b1ed630448f28bb1174a44dc7d18e0320fa344262ed14723c237e47f389e70d561ae41a1869d1ae2354c7b28ac50d5e3d746848f3b20d2040c542869918a2234c6818c5d1ae632548898c5b0d2e3f5409a8c291dc23fa43568c0d18862e6c67d907d23ca258489b4cfda3c2061435c867d0d5d39ae34c85751cd611c47b04d59a3c243b40c286b90cfa1aba876d1470d3243b434e8f3b20d231447b28f5d0212040c0858d090d5e383c6ea867d0d0e04d435c8d591ae20d0c87f8cfd18ea303414f902a9e77348434e91790d5d34fe7e08ca51a7e3cea675cceb0d3935766ae8ed4a2131a7c8848bf3170a304269acd350d6d3e6e7cd8dc69b773e6c6dd4f619f363d8282bc3170d69447618c86b49abb0c4435a4e27848a1ad26b3c2cf0d6942e616986b4a3030c4c35a4cd1864e1ad258ac2d70d6932b617f86b49e330bf435a4dfd865e1ad27a6cddb0d3933be67786ae97c72f8c7a65193a32637f275ac5ed0d393a067408698a1cb439475a4f0d9bf23c3478c4ef19bf23bc478c4d259bf2349478c4ca5994a32b27e0cfc1195935f66fc8d7c966b37e459a51f19bf247c28e1cdf9238532ae34e86af1a4245e2837cf9b20dd2e1606e8b849b3b1ab41368d9c99ef2b8c7cd8ae4a243478409d8c729db347846fc88d315ca2b1435788a31db2448467b4eb1827a36b407c8c7ca0d347846fc90691d6232ac4af86af0d322c5466891810d7242e449c88d30d464454451908d1f8232b465988c91ac638cc44a88ab118a47044968d551ace389c6818e87236a276c58d89311aae357488e90971dda3bc478c8f070e3a19f47cd9057215a1a5c5f48da515c644cc68a90091c56444c3558c5101a600ec69680e302b6057470790990fd20c2c03890491002311c8458cb51d4e3a6478b910f15e640348ea8a8522ce3cc48bd914a99a31a648348eb119561a8c3508eaf0d5e1c747cd8cd10c5642b434b80d321721ae458a8d711f8e1ab472b8dbb20122f9a72bc69704da395c34786871cb2341c1538e031c2a38440ff81fd223242627e3c5f30d5d32ae8f086af19563f1c35c90b90d413ac683486af162a1a648d485f30d5932ae8a38faaa0d31a646849069195615d42b88eb11f6a41dc5b84caba0d21abc71586af0d3232ac85c86a117d219f48878b1518a2302462e8d73222631ac34b8c270c46034c7ee8f7f04ca1aac2f9914aa1733e6c85c4c0999561abc33e8f9b181247846fc90690d3234247148bd319f61ab461286af162a45ec655867d1f36415c8878af3114642347e08cad196644544008d0311a62b8c67f86250d4224e47198f09112a44744558f0b1c264634856869701a6318c6058b45150a452c4f28f271c0e31f4095812f12be3a1c8da8df5201a35c433591769e4f37e44518fc1195a22544558cb31a063c2488e86ad15e63c9c882900d12be3a1c8da8df4a2971ab40698c63042e00ec8a58c1105de42fc7014c0b8d5e17645f386ab0486302a785d1e10d5e19f47cd90571a12068478585d71a2e44ec8ac80d31cc642a2785c6af0cfa3e6c82b88d31e16034c34b871d21593c2e8f08df9114642347e08cad0c4a1a847198895115624e468181811d0e46d44af8f9b15c6063480681890342) (ReplayFast.packedGroup 6 0x353e755869f2306353c7078cf51eb62cbc7be912f19e21ae41b490f320ca2d8c6ae8c0ca1073aac34f918319be420c72f8cf51efa33c48bd8368a1071a7c8c18cdf21063acc8168f7d1c6a1a5a7b2ccdf1eca2e64755869d1eaa1a7c8c190b71a8a420c7ec902d0d421a5c85c86d50d72339c79f8bcd1ef9351634f8cdf02de05d467383690daa351481686969fb3337c841902d0d2e1b547ec9160a16f3d5434f91830d3a3d947558b9919be397c7078cf502de3df4678917b06d13d567b28eab1eaa1a847578eb3216d3d56792869d1bf21a5c66f8f5518aa32e48648d9d0d55432634e88bd1e4a234c6fc8f55091a439449c8cb90d5a3d9485c86b921922fa47558b99211a337c6818cf91d5a200478f89e51efa2f6c2568df31146443c71986af15e645c46ed8cf7195a342c6fa4f559eca42e435c90c917d23c9434e8df90d2e234c6cb8eab1732423445e8cdf1eb23d54331915908a211248a48d4515e640ec4518cf11a7233dc35589e51c661abc85b8f43195a17cc6ed89391a1620046faca851be937e681e84591eb140ee58a903aa10735143318d38a16f129479d8f7c9e4b3c9434e4eaf9a42460c7574f1f99e219247014df592be3f046598b55125e355c59a889511563a1c8da8df49e4b1c743574cfba02618ac31486a119f634248485027a04e1aaa63fd0b9230231fa813cb15204d32966528895115623148e089271e4a3c7c8da90b7181a43a48418df91f6d41be2ed867d20dd432686491e09bf337e46b24ebb9d764782880cdf92201451e8a390aea123451c84851b59bf246d267bccf720193ade67b8eb69d573aac8f050839bf2420a777ccf71ddd3c5e6fc8f16a06706848f050b9831a47827b2d1471ec93d768a38f5c9dbb34847b0872d1db93cee34e8f3b0d5a17cc3574f3b8d3a1abc8bc86af0d3a234c2f9914723c23cec78c8cad1a421abc85c869d20661a646cb8c51206e1a840c0908f1c26342469f86ab1b1e391c8f18697205211648818eb520ee3d648ad8def1edd34fe8f091471e761a7485c90370d42423c68486af0302384c34c903318a2348478c8cad1b2e17c469f903d08b217b488190771eb2456c8608e311bde3e9269fd1e11e761a8486481810d3a1a648198c511a4231ec78c8cad21721a5c69f8daf1c4e430c1a4834b1aee30343658eb0a1871a74357826d1c0934fe8a391e119ee37e449c8d030d3220043508be91a7e38cc861869d206631446908c7b1146225445588cb180e24ac6aa8f3b1e32415c8f288c52382249c79291f1195a447485b90b9030243240948127211e02dc34b90810d5e46e435c8fff193e24bc6588d571e1a35f47838e13158a09b4579900d2036308c6ca8e4121163c748da8eff1c722a1280dd01b1ea2304277fccf71bf2284c7e68a051de6276c84b8a091e263c546818eff20aa38748248bd721d23592840d075210200d46bb51b9a1e646e281bd1471a4242e434e903318a23cec81b86971b1e33ac49b908f1a124372675d1e1228e33dc6fc8f3b2172348434e903318a240dc34b8d8f0d323abc4b08d031e32365c7a3845b19d6200472d8ca5228223246b1892b18f6228c6428895115623148e089271e22470c6588b55125e3bc47878b351e0e1abc74f8d791f0230cc68f8ac5195a3c9478f91b51f2e1ae473a818506863eac87a8d5320b234247c48e811d962bcc69a8eef0226310c8c990790af22a126c7c6ab204f391c8134f97a28e47846fc8f3b0d3a1a648198d97217231446908c7b1e8e347c6818f1908b633ac4008e5b194a45044648d631256228c6428895115623148e089271e223abc4b08cb116aa24bc7788f0f166a3c1c3578e9f1af240dc5098cad04da3e5c0948d8f1a12459c7d58f5d16e6060c85b8c47211632d47538e991e2e2c7c2f88af2963f37e467b91c31a0633ac4518ca5112a22ac46291c1124e3c9478f91b51f9a44f45038ef3150a425c5058f1313b63c5434b8ac5163e38744f28e671d79363e34c90331a421a7474f8d9718a23d1c22d8f3b0d5e363c85c8c7b1a3e3ccc6818f1919d6200472d8ca5228223246b1892b1146321444a88ab118a47044938f111d5e25846588b55125e3bc47878b351e0e35e481b8f81142632b41368e8109b2135c2f88ddb17ea123457985d31a162c7c5f18f6d0a7a279269ad1e104da42e434e8f3b030a43cc1a18d35239236bc5d1901a9f2f40cc34e8d210d32365c6288c7b1a3e42e45cc810f1d02464c1f08f969e671a64654848b1732043c7998be2963f33dc6fc91e1150a2c7c8e190971a0633ac4518ca5112a22ac46291c1124e3c9478f91b51f9a282c78989db158a4034777900b238a2044407902f216e27f44fd9075012a025c5b981e9209202fc86a8c1b024e317a85cd1471bf233dc34e90330d32365c6288d0310023cec85c8d67162a479435786ab13ca429c6908cad18f6228c76291210d4224dc72d8f471d3e3abc652845b12c245046428b55112a24bc4558d57118a2cd460c8ccd1eca2e6435c8e8107c23a1446991c1124e3c9478f91b50be21c746ed9149091a2bcc685817317c240345428caaa38b37e48e1909714123c4c6818cb11a4a3c1c65288951156471453b8a7920920a1487490b71d3930668a38cf71bf2429c69086992066314489086a11d5e258449b8d031e7642e434e8d6723ca))) (q (q (ReplayFast.packedGroup 5 0x395444a8e5b06120c2c79d895f2386425c78a8801188e320474391b513b63f3478b8e991d4e3a6c6ca8ee118863c142be8f6119f61ab45c78ee313c93f3635785db1b762a146a9869d092e2b147e689db227a282c8ea8a07188633248f991df08aa15f41cc84731ec213847344c0d9a421a7463d91830d421abc6b986970bb636ec5428d53158a3d0c4699115163624bc65889371aae3c348468fc1228223246b1892b1aaa35f47838e55112a396c184830b2356303479d895f2386425c8748f5d213639047538ee119023a646218e871e2e46d48ee4d738d3a125c63d8d731d0642b27aed0e910023a6a6ddc57b0d1e36ea792cf251eba3aac8e586ac9d573aac7ae90e50d422fa449c8f5915e6365c7b28f25211a3f0445e8cdf1e3245c46908f43195a460c63d8f490d5e228c79d8e3311a637e42f98895229e284c4558e87236a353435c8cf71bea381c5798cdf195a353467b86b91e76257c49c8f43211a3f044518cb316aa24bc6ab8b3511a623246b1892b1aaa470c84b8fcd14163c4c6588d251e0e3c5461686970d4238cc6198dfd022642cc81390751802342c89c8a851f7a44048748c6e9beb1a5c01d88010d5627946858df49bfb234c3508e33127237f46688b151b1631f435589e52066342c683915516ea44e44008ca49c0f3cec4af89391f8232cc5aa892f1aae2cd446988c91ac624ac6aa91c3212e1a84719889511563a1c8da8fcd14163c4c6588d251e0e3c5466f8e0720ea300489c8fbd21d240f47208d0b21162a148804fbd92723f046598b55125e355c59a88c91ac624ac6aa91c3212e3f345058cb11a4a3c1c78a8fbd227a3c5c74c8ea7196a422c4008c469a9b30cc3508d4d230242e463f80f701f603e47188dad181945c67ac8cdf22e13c6666f8f1922e13d767928eab1eb2234c45e908d0d5e17cc3568f5d0892337c7a685e704da34e47a18cad1e323abc50984511e76257c7e088a319662d544648d6312622fec44a88ab118a47044968f0f166a249c78891c3212e24e474391b51f9a282c7898eed1de23c1c78a90a313aa1a843578c2d0d5a116434b844908b635e4562915915e6380c5d989e513d6281c77991c71c0e30446ca8e41211632d47538e991e2e3c8483190b91db242248c0814118f9418e35c90631d6d471e56286af20ea0cfc50086b91d6e471c6858f01150a45425d9c6ad00762c540898e071766085c70c4f5d88b2409c34b503da04e1a5a7acc5f10d5d3aae792869f1d5645647ac903d01a61a5a755ceab1eba342434f918319be397c841917b1a71420e2f886ae9d573cec755869f23063c9466f90831a9e45647ac8eb31805) (ReplayFast.packedGroup 3 0xc2c8d58cdf1ae23aec5cf8df70d2e0e647fb8c670d56085c0db8e191a822e5c7ed8dbb0d5d3f6e0db8fdb1dc62d6c8d39109175e0cfc676511399be15f42b885750d56444c669917b1d594646690869d18f639d48488d0921722fa48c18cdf068246441ae827d1d7215f42b885750d56444c7568cd29d73460c6908edd1d723d828c8ccdf232139d673a83410d3a1abc1328e049ceb1a84690869d18f6460c357906f1cea303477785f115e530366068d210d3a31ec8c186af0bb636ec1418b5b0d4235cc5428d531ae2125c5628f4311a6445458d892f196224dc6ab8f0d211a3f048a088c91ac624ac6aa8d7d1e0e)) (q (ReplayFast.packedGroup 2 0x1ae4690869d18f6460c5f486a120de1aba5f4ce750d72348434e8c7b23062fa48488edd222634248d48d0f0d5a33bc80950918bb61aba73acd210d3a31ec8c18e750bb61aba73ac69d1a4231ec8c18e7517d242446849113228e32a48c88f6119f61ab46908c7b23063d8467f8edd2122342485c8be90612) (ReplayFast.packedGroup 1 0x34c8d210d6e31843574d219a423cec3514d219a421abc8bc869c9a431a746908e751e4a460c34f8d97090e3d1a73ac69d1cea34848344e759cea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000000110000000000000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000110000000000000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000000000110000000000000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 184, 188, 237] 0x200000000000110000000000000100010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

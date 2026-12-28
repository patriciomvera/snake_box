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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb4d622c2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10e615266)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x141e7c284)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcdd94242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x13b846)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf85e93d0)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x173ee02a0)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xc057923a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x11a62d26e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b826)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x1576a7290)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x130e5a27a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1318b2)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x18ff182b0)) (leaf 0x13225444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 20 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 30 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11c888)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11462126a)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14ce9228a)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x123896)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12be5049e)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12f82e)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x181efc2a8)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xc6d8630a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x139842)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x1656c3298)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12689c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x136e6627e)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x109e0c416)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b22644b889) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 35 3 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xb7d68236)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x111e1c268)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe5dc4386)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x144858)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xd159b244)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12964b494)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfadee3da)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x17aeee2a4)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xc357f2fc)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11de34466)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf15db3b4)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x15e6b5294)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xdbdb035e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x133e6027c)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0x132834)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x1ae2644b887) (leaf 0x63e)) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 15 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 75 [76, 67, 107] (by decide)),(finish h)⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xbd5732e4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x116e2626c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12a8a4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1478de)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd5da4346)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12de544a6)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x130830)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1887092ac)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xca58d240)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13a8c4)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12d82a)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x16ced229c)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13b66f280)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x10c611266)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d893) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 29 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb6d662ca)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10fe18268)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x128820)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1438d6)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x122814)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x128649490)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12e82c)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x1776e72a2)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x11e88c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc216428821) (leaf 0x11c63126e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf05d93b0)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x14a22442805) (leaf 0x15aeae55a)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xdadae24a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13e84c)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x105e04262)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x2b9)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 34 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 66 [68, 82, 2] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(start h 4 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11562326a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea5cd252)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14fe9828c)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd4da2246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa)) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x120810)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12263d272)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15226444885) (leaf 0x168eca29a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x10ae0e41a)) (leaf 0x1f636c698cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb956b2d4)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x11361f26a)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x149e8c288)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd259d338)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12a64d498)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xd216424847) (leaf 0xfbdf03de)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x17e6f52a6)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc4581300)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f637270)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12c8a8)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x161ebc296)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdcdb2362)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x134e6227c)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x108e0a412)) (leaf 0x3b03e0700d91ac35064058)) (.fork (leaf 0x1422644b895) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 52] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xbe57523a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x118e2a26c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xed5d3254)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd75a7248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12fe5827a)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x102dfe260)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x13225442815) (leaf 0x1578fe)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x121812)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643274)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e73cc)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x1706d929e)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12781e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13ee764ea)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x10d613266)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1762744d893) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 54 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb5d642c6)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x134838)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe3dc024e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x142e7e284)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x127e48276)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf8dea3d2)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x151872)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xc157b2f4)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x11b62f26e)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xefdd8256)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x14a22442883) (leaf 0x157ea8290)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x12581a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x105603262)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x2b5)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 34 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 66 [65, 68, 82] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xbb56f238)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x114e2226a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14685c)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd45a1246)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x12c6514a0)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfddf425e)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x15587a)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc7d8830e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12163b272)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf4de2258)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x19226444887) (leaf 0x14d86a)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10a60d418)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 35 4 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 19 5 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb85692d0)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x148e8a288)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd1d9c336)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x129e4c496)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xfb5ef3dc)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1538f6)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc3d802fe)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11ee36270)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf1ddc3b6)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x14b866)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdc5b1360)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13466127c)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x108609264)) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b817) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 43 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11d80a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x117e2826c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xecdd2254)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd65a5348)) (leaf 0x1131b1)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13d8ca)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x188f0a612)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xcb58f240)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x124e42274)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf6de625a)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x14f8ee)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe0dba24c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13be704de)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x10ce12266)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11b886)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110e1a268)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe55c3250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x10317b) (leaf 0x145e84286)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd0599244)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x128e4a492)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfa5ed25c)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1528f4)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc257d23c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11d633270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf0dda3b2)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14a864)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xdb5af35c)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13365f27c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x106e06262)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x13e2644b817) (leaf 0x2bd)) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 12 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 75 [76, 79, 11] (by decide)),(start h 6 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xbc5712e0)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13683c)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeb5cf252)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x150e9a28c)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xd55a3344)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xffdf825e)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x15687c)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xc958b240)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12363f272)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf5de4258)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x13222442809) (leaf 0x14e8ec)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdfdb824c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1338b6)) (leaf 0x1f636c6989b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xba56d2d8)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x113e2026a)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe7dc838e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1458da)) (leaf 0x2023fc7d8df)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd2d9e33a)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x10616d) (leaf 0x13c8c8)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfc5f13e0)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1548f8)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc5d84306)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11fe38270)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf3de0258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x14c868)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xdd5b3364)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13f84e)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10960b414)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1b22644b895) (leaf 0x2023fc788ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 6 2 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xbf57723a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1378be)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xee5d5254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1488e0)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd85a9248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x13065927a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x103e00260)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x18c711620)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xccd92242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x126645274)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf7de83ce)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x150870)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x142854)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x10de14266)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1762744d88b) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb55632c4)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10e615428)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe35bf24e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14267d284)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xce595242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13b8c6)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf8dea25a)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x173ee05be)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc0d7a2f2)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x11ae2e26e)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12b8a6)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x12621441803) (leaf 0x1576a754c)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd9dac248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x104e02262)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x2b3)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x114621440)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe8dca252)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14d69328a)) (leaf 0x1fe3ec7b87f)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd3da0246)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12c651278)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f8ae)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x181efc5f6)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc758730c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x120e3a272)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x13222443885) (leaf 0x165ec4298)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde5b524c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13766727e)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d264)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x2023fc7e8fb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 10 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 4 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 13 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xb8569236)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13583a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1448d8)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd1d9c244)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x129e4c276)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x18e15c23807) (leaf 0xfb5ef25c)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x16224447889) (leaf 0x153876)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc3d8023c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11e635270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf1ddc256)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15eeb6294)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xdc5b124a)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x133e604be)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1328b4)) (leaf 0x1c23644c859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1fe3ec5f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xbdd742e6)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11762726c)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xec5d1254)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd65a5246)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13d84a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1015fb260)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x188f0a2ac)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xcad8e240)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124641274)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14f86e)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe05b9370)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13be70280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x10c611420)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 10 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11b806)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110619268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1288a0)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x145683286)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x122894)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x128e4a276)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x12e8ac)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x152874)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc1d7c23c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1388c0)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf0dda256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15b6af55c)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdb5af24a)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13e8cc)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x106605262)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x2bb)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xbc571238)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x115623444)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xeadce252)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x15069928c)) (leaf 0x1fe37c5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd4da2342)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12d653278)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xff5f725e)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x1857032aa)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x120890)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x122e3e272)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf55e33c4)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1696cb29a)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdf5b736c)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1408d0)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x133836)) (leaf 0x1b634c6589b)) (.fork (leaf 0x3605009912c25044018) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 3 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 19 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xb9d6c2d6)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f43c)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe7dc8250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14585a)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd2d9e244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x13c848)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0xfc5f125c)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x154878)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc4d82302)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11f63746c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf35df258)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x1626bd296)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdd5b324a)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x134e624c2)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10960b264)) (leaf 0x1151d9)) (.fork (leaf 0x13225c4a889) (leaf 0x2023e4788e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 28 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 5 7 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 19 2 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xbed7623a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13783e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xeddd4254)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1546a1540)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd7da8248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12fe584ae)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x1035ff260)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x18c7112ae)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x121892)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x125e44274)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf7de825a)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x1706d95b0)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x10d613424)) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a26c4981b) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(prev h 54 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb65652c8)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10f617268)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe45c124e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x143856)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcf597242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x128649276)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf95eb3d4)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x176ee62a2)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11e80c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11be3026e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x157ea854e)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x12589a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13165b4b4)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x105603404)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x2b7)) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 27 2 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(start h 3 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbbd70238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x114e22442)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x1468dc)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd45a1340)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12ce52278)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfe5f525e)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x13225449885) (leaf 0x1558fa)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc8589310)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x121e3c272)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xf4de23c2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x13224444885) (leaf 0x14d8ea)) (leaf 0x78070)))) (.fork (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xdedb636a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x10ae0e264)) (leaf 0x1be36c6989b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(prev h 19 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(prev h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb8d6a2d2)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x112e1e26a)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe75c7250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x14968b288)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd259d244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12a64d276)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xfbdf025c)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x17def42a6)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc458123c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11ee3646a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf25dd3b8)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14b8e6)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xdcdb224a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x108177) (leaf 0x1346614c0)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x108e0a264)) (leaf 0x1b23244c859)) (.fork (leaf 0x1ae2644b817) (leaf 0x1e23a4688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 43 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x11d88a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11862926c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xecdd23a2)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x124818)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12f65727a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x1025fd260)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x15787e)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcbd90240)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x124e42482)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x16fed829e)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13e6754e8)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x10ce12422)) (leaf 0x1c23746689d)) (.fork (leaf 0x13a26c4988b) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 33 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb7567236)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11161b268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe5dc4250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x104a07) (leaf 0x146685286)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xd0d9a244)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12964b276)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xfadee25c)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x17a6ed2a4)) (leaf 0xd212414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xc2d7e23c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11de34270)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf15db256)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x14a8e4)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xdbdb024a)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f4bc)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x107607262)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x2bf)) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 9 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(start h 7 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xbcd722e2)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11662526c)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12a824)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14785e)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd5da4246)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12de54278)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1005f925e)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x1568fc)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc9d8c240)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13a844)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf5de43c6)) (leaf 0x1b632c4584b)) (.fork (.fork (leaf 0x19226448889) (leaf 0x16c6d129c)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdfdb836e)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10be10266)) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 7 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 19 7 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x11c808)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x113e2043e)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x129822)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14c69128a)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x123816)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12be50278)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfcdf225c)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x1816fb2a8)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc6585308)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11fe3846e)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf3de03be)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x14c8e8)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12681c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13f8ce)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x109e0c264)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1422644b889) (leaf 0x2023f47c8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 28 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xbfd7823a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x119e2c26e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xeedd63aa)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x156ea6290)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1306594b0)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x131832)) (leaf 0x3d86f0d81ae3184b056)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x158880)) (leaf 0x1fa3ec3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcd593242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126e46274)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xf85e925a)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1736df2a0)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xe25bd24e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1428d4)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10de14426)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62744d88b) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 30 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350c4304d3f9aa634fc4274d53908e21246a7cd4f0ea60e3c3aa4d4f809a1d3c1c587549a9b2f6c6a6892c97b7247c68e89209a9b35346a58d471236242c45b8bdb118222bc45888a11126222c1ec875097b734546a68d3f1a86344c6a38bdf123622dc48e89051aa223c446b8bdb109e21846a78871110222526a8c90b1212237c3d088e09a9f34fc6a18d1317be242c48488d711b2231446388bf115a2f6c427886110e222044488889111601ec206875297b7231c462890b1212211c424807d081e1d4a6a6cd151a9a241a68ac8f91a2a23ea6a6cd4d1a8e352c47a88f711be23845ed88931162351446b8d49918a1e7c4634d45916e23025edc8e111be22243ce888a9a97351c6a588989a8f351c5ef88829a8f351c68988729a8f350c6a388629a9b34fc6a64d439a7e350c4284d3f9a7e34f441e4d3f9a7e350469d88271052207c41088110ffa1fdc3c387f89a9b35346a18d471a962f7c68988dd116e230446d88c7118a21444318873110622644588893112a2224445888110e221844278847109201fc20987529a97352c5ef88849a97352c68988749a97351c6a588649a8f350c6a388549a87350c69e883e9a8734fc6a1882c9a7f350469f88129a83202c687880c9a9b353445b88c29a9b35346a38d4b17be344c69e8d3f116622d444f88a11a8220fc42a886510ea221444b88991116220c439886310a220f45ed8813104e20841ed875097b7202c5ed880c9a83350c69f882b105a20844098c5b101935366a68bdf1a26352c6a38d3d1a8634fc69d889b113a2224442887510ca214c42a8847107e20ac416881f102a00743fb87fc9a8f34f46a388409a7b20d468888369a9b2f7c6a6888697bf21e468d887a9a9b344c6a688769a2721a4689886a9a9b352c6a688669a97352c6a3885710b2211c420883517be20da6a6cd4d1a96216a6a6cd4d1a7a21126a6cd4d1a8220ca6a6cd4d1a8a20726a6cd4d1a9220226a6cbcf179a1fd26a5cd3d1a8e210a69ecd411a7a20c26a0cd451a82206a6a2cd491a8a201a6a4cbcd17961fca6a3cd3d1a8620ba69ecd411a7a20626a0cd451a8220126a2cbcb17921fc26a1cd3d1a7e205a69ecd411a7a200a6a0cbc9178e1fba69fcd3d1a76200269ecbc7178a1fb269dcbc517861faa69bcd37171134e65c38d378ed22e12695cd2b14d934d66958a6a9a6734ac5344d319a56299a697cd2b14c934b65318d2b8ebe2982694c0090f7a002a693c0090f76002a692c0090f72002a691c0050f6e001a690c0050f6a001a68fc0050f66001a68ec0090f46002a68dc0050f36001a68cc0010f32000a68bc0010f2e000a68ac0010f2a000a689c0010f26000a688c0010f22000a687c0010f1a000a686c76b0ec21df2685c7690ebe1dea684c7610ed61de2683c75f0ed21dda682c6570015340e32a800a9a0318fc0054cff8c7a002a67ec63b001533ee31c800a99f318dc0054cf78c6a002a67ac633001533ce317800a99e318b40054cef8c56002a676c00b0c520022675c00b0c4e0022674c00b0c4a0022673c00b0c460022672c00b0c420022671c5ed000d33862f5800699bf17a40034cdd8bce001a66dc5e5000d33662f1800699af17840034cd58bbe001a669c5dd000d33462de8006999f16ec0034ccd8b72001a665c5b7000d33262da8006998f16cc0034cc58b62001a661c5af000d33062d68006997f16ac0034cbd8b4e001a65dc5a5000d32e62d18006996f16840034cb58b3e001a659c59d000d32c62cd8006995f001c2cc8004995b001c2cb80049957001c2ca80049953001c2c98004994f001c2c88004994b001c2c780049947160c0014ca18b02000a64fc57f000532762be8002993715ec0014c998946000a64bc4a10005325624f8002992712740014c91888e002a647c44500153236221800a991711040054c89887e002a643c42f000532162168002990710ac0014c818742001a63fc39f000d31f61ce800698f70e6c0034c798732001a63bc397000d31d61ca800698e70e4c0014c7180060e440004c6f86f2000a636c377000531ae1ba800298d30d840014c6786be000a632c35d0005318e1ad800298c30d640014c5f86ae000a62ec3550005316e1a9800298b30a540044c578526002262ac2910011314e147800898a30a340044c4f85160022626c2890011312e13b8008989309d40044c4784e60022622c2710011310e1378008988309b40044c3f84d6002261ec267001130ee13280089873098c0044c37801209840054c358012097c0054c33801209740054c318012096c0054c2f801209640054c2d84160012615c209000930a61038004984f08140024c2584060012611c1f3000930860f88004983f07bc0024c1d83da001260dc1eb000930660f48004982f079c0024c1583ca0012609c1e1000930460ef8004981f00140ee8006981b00140ed8006981700140ec8006981300140eb8006980f07240004c05838e0002601c1c500013006070800097ff02740044bfd813600225fdc09900112fe604b800897ef02540044bf5812600225f9c08700012fc602f800497df01740024bed80b600125f5c05900092fa602b800497cf01540024be580a600125f1c05100012f86000804f00052f7e023800097bb01140004bdb806600025ecc03100012f5e017800097ab00b40004bd38056) (ReplayFast.packedGroup 6 0x2f740e14ebf817602fc3b94ebd8e9e0d443e1834c9d573aac35f87589d7706f43b24d6f9ade1d5a75cc0cb1a153ade21387529d6b1d441b885d507c53ace5fd8d0a9cd339a43ac4eb19d5e0c243b84eaf8de21bf43b783030eb53ab6372876c9d5737ac166876c9d530fb43a84ea78eb23a7c26180fd0eb53a9636e876c9d473a147378dd89d4316243b24e9f82521d6274ec2eb0ed92f963ac8be717ca04a274dc1430eb5370e1588dc30ed93a66048843502d53a5e3b281cf02f606f274ac77102aa0b0c6e74e938ea6108c3e284209d231db432686dc9d1f02043a94e8d82aa05240ab87710eb61bbc39a4e8b833a1d8a744c75308461f242134e878eaa1d4c73d8775083e31bc24d4e858cc2196c6864e83824e1d62740c6710cea343273fc3f307fa1dd273ec14d02e537be22f8dee9cf70df41c087749cf31dbc157831e9cef14cc1a54e758ede0be4739c3210f620c7a738c14d02e139be332865f1a1939b624285149cd705740a68e391cd312dc3ad4e678eaa121424d4e65824a1d626b2c76d0e823592731c74f0f12397a730c3230edd397e012874e9cbb17fc3884e519ca22c2a727ce4f16b1396e7288b0c9cb339445874e579c9e2d6a72ac7530bde394e20084209ca32c1c6908b089c9f2d546938b569c9b1dbc180831e9c1312147044e418eb205547204e4b82aa1d640aa814d02ba1d6c724c4b709f5387e70f8b1e9c8f387c5904e459c3e2c8a721cb2f046a2cc2720c2c3024938fe10b81e298eb04243ab4cbd8ea610742108cbd18ea342271ecd211a0d38ee69282689c73144c3ad4e37875a0efc6844e35825a1d62719c6050c061dbc11187649c631d5c15781089c5f06843b14e2d880601e43ad4e2b8d161a54714c31b0edd389e17c831c9c4b193c32880d29c47371c36e8cf70c923432710c31f0edd387e58d8d231639387615b8e1b8d3a1d5a70cc15502e9315619b8c550675385e371876c9bbb377408284de9c2b17c42fd8d089c27028c05a80d69c231d5c34584e299331dc439a87331932383e65187749c1b33441e98ccb0eb20554705c7330ee1382623f8d0c9c031b843f086dc9b9b1dc43978cdb0e6937de0a68149029e37dc6e686490ecd311e6238d0a9b9b1dc43ac86ad0e761a2c3748dcd1be61d426e6c7710dda1ccc669871a9c0719243b34df7829e05240a68df701ce380a6ffc37b084d380e3ac87711c061bb46ff8dcd1a1a1cec34586ad1c021ba432187669c0b023421c87529c031dc43ac86ad1be61d426e6c7710e761a2c3ac86ad1b9a12e46fc84fd09f632247008e0501aa03443c1874f09d20edc3a84e05850a0a0c3748763198a17246844e039bfe1dc439d868b0eb21ab439a8e031a1a373425c8df909fa3224702828505061ba43b185d50ea1381e12a87af04a1381606a80d10f061d3c27483b70ea1380e33087669c030f143a84dff8ee21cec3ac86ad0dd61cd432d87669beb1d6427e84f7097637ee6658d089bef1dc439d868b0eb21ab437186e51bee039c3b8873b0eb21ab439a87590d5a37ec6fe8df49bf71f643b18cf50d161d646fd803d0ea21d3c1db8dfd1a1a12e422684e89bfb196c3b34dfb8fb21d8c1438cf50eb21ab40688df91a1a196c3b34df98eb212e423284fc9bef1d64356868b0e761b8c3768df30ea137d66e686471a1937ce3ac85cd0b8a37c668484bb078a13ea6f7c4611a1937b61a7874e9bd71adc357875905a21dc26f4c2f9063d379e10e82190ea60e343b24de588a611246864de38e321dba6f0c66b0ecd377e17d86fd0ee1377622a87549bb71d441e283a907d1376619e87709baf349c6854dd583f607dc6834dd3821a1d5a6e8c751007a010c3a783b707c5373e19d87709b9b1d6422f84b909f9372e14282ea9b930edc26f4dc78eda1b8c3ed86e09b8b068c3b14dc38d2a0af43ab4dc197822f426a2cd4515cd36fe6a28ae49b7b35145714dbb9a8a2b8268bcd17135d36e668b89ac9b6f345c4d54db59a2e26a26d9cd17134d36c668b89a49a9b353449f4bdb97b624aa6d7cbdb125136b65ed89269b572f6c4924da997b6248a68acd151209369e68a89029b4b34544804da39a2a23fa6d0cd1511f9352e6a588f29b3f352c4784d479a8e23526cecd4711a5350e6a188aa9b37350c4544d599ab2223a6cccd5911192f7e5ef887e9b2f2f7c43e4d139a2621ba6cacd1310d934fe69f885e9aa7354c4264d939aa6212a69ecd3d1075364669e88389a8335044084d8f9a82203a69dcd3b0ffd363669d87fc9b172f0c3f44d898ed61a8a6c3c76b0d4136163b584cc9b071da41854d818ed20b4a6bfc75f032935f63af81889af704443ab4d7980521d3a6bbc2c30eb135d625b84c31ae704ac3ac4d718eae35be22784de9adb1d5c0aa814d0eb21d6c25b84e29ad7022c3a8875306e20ec41f14d69829204aa6b3c5850cce1a126b2c76d0d5a1b7a6b1c1710eb930561278c1504a535863b2820f0356070a6afc7610e9e1d940c385409abb1d8c0bd81cf0339356e6928299057209a26aac6ef0e29351656e8d1915bd345e4d08d171345352e6a388d91a9635126a3cd431a8e35526a5cd471a9622c26a1cd591a8622426a3cd431a8e22526acc8891116355e6ab8753076a1d426abc0690e9e0ee43a84d55915a22dc45f4d439a862f7c4404d439a86344c4384d439a7e)) (q (ReplayFast.packedGroup 6 0x404e2128752a0230d443a7500f87c61d42806c3eb0ea1402e2708756a013137c3ab500783821d92802c0830ea5400e1f48750a00300843a74fff8aca1d8a67dc5630ec5340e6818cfa9ffb03bc26487589ff70db43a84ff98ae61d926efceb11bbe1d6a7fbcd1f0b513fd60a481550eb61bbc3b84c25984a309c7754f498cce19a43ba4c8f8eda0b0c7cd4cfb99f6323a6f5cdeb1e913e6620e8eb7196233647cc4d718eae0ec46b84ff3896e3a9a6a0cd4110493b5e76b89b29fe33b5c4da4fef9dae26da7f6ca0514113fae5028a0a9fd328145034fe7945a28c27f2ca2d14653f8e5168a2e9eef3ddc5204fe19eee290a7efcf77147d3dd67ba8b009ee73dcc5944f719ee22d427b7cf6f16c13db67b68b689ed33da45c74f3f9e7e2e5a79ecf3d17513f7676b89b89fb73b5c4dd4fd9940a28327ebca05141d3f565028a109fa728b451a4fd1945a28da7e7ca2d14713f367bb8a449f973ddc5234fc99eea2c0a7e3cf7516093f167b98b2a9f873dcc5964fc19ee22d4a7dfcf6f16c53ef67b68b6a9f773b5c4de4fb99eee29227dbcf3d17552f6e5ed893c9f6b3da45c84fb39e7e2e626a6cd4d12ad3ec624484811a193ebe78482350e713eb605080a91a1537ae1628deb0ed93eae3b685d10dc53ea615082a31a153e9e29c86309f4b370c15786dc9d3312a43b34ef39b3e1d527a0c771197e330c3994f9b85de1db2786cf0d0ecd3e7e2eb87509f3b1ab47564f938eaa3e4c3a987671b3e12a47624f939f260c5418983171f3a07fc7cf870f0d161d5c3aa8f7d0ea23e6c1278f41011610746ab83af0212029c3a74f9b8b8a1d9c0ea81cf1f363bcc2548e991d8a32f467084209f3f3e740ff8f930ece1d1c18a87bf062e3e7c3b281cf049e3d0404587510b9a17147d2875b1f021d547be871b1d6e17cc1d28d089f4b3e943ac81490ece3b9c3aa4fa5862e1efc3b387471f3e1d940e7824f01163d0417c87710d5a1d443df87670e8e0c5418b87551efa1c6c2f98efd1a120e9475b8c7f1dce05240a784fa9f4717cc77e4fa18d5a1dc27cfc5ff0e353e767c985d10ea135a66b487589f3712b43b34f9998fe34227cbc14902e53e560a4814f0ee21d643568732991f323c6864f9386261db41008f789f231a6426f4f8f880238e27c6cd031a193e2e17c875a9ea71d5c25d8f529d573aac19487369f130c9c3b88f7b1e293e1e63b8c7b1c713e1625b84e69f070c9c3b88eab1ef61cca7c0c3f9080234227bfc4b1095e05ca7becd4f070a0e3474b874e9ef7055c29387589ef31db414182e89b3f12b43b34d4b834a06b43b94d8d85ee0cea69dc4e70ead35463a780210efe009a69ec3b31df9354e3a883e307da17142e68c771a11345645b88bc9a9b35345edcbdb1a2a350c6ac8bdf1a2634fc6a98d3d1a8220944108d510e9e00fc40f4d519a2a350c6ac8bdf1a2634fc6a98d3d1a822094410875106da207a68acd151a8e22dc45e4d159a2a24646d389171aa223b26a0cd411a76362c3f387e51b1a1fdc3c087f89a2b34546a58d9d118e23146cf88df0f3e238276bc7670eaa12b44d84f779eee1d6c76b875d147a053c51d4f779eee1dc451e852514753b5e51e8ed714753dde51e8ed314753dd657e8d1f15fd3dce7b98753164e087c5924f73964e38cc5924f71969a34945a74f6f96be1d9c7868b5c9edb2d946948b669e7b3cf43ad8f6d0ede2e9c6ef8ba49edb2e945d38f3d1ed71bdc3ad4f3d974e3ac45d24f6997163da43b68f3d0ede38745c64f6997162e3479e868d0edd3cfe5c98b951e7e3d2675587709e7f3cfc7a4876c9ecf03a40864f4f9b863d3a7b2c7670c9a1a127b1c46b0ee93d866f586ad1b9d3d7e06280bd0ee53d76537853514e13d6e5408a830aae152c3ba4f598d5a385a7abcedd01a13d563ae809102dd3d4e1d484e29ea313ec3ac4f4f8e1e0c6a7a6cd231a113d2e25e80fd0eb13d265c982c517293d1e27387569e8b2ee45dd4f4385860bc27a0c09108761d7279fcb931bd62e5279ecb8b1b862e3279dc76f0bfe3bd279cc76d05920bb279bc1450eb53cd61f387509e6702dc05987729e573cac3b64f31817203246854ea183a63a82797c757021235ec15d8f2d81da341a795c2af05d13c5e78b87709e53227c1ea88a09e4f0cac3b84f259a363422791c06b03c53c864a0846312853c7e10c876e9e3b1d942bb87d50ae93c6e1a5874e9e3305340a4814f0ee21d6478bc6ad1e113c563b88eab1e113c4e0fe876c9e231b0c7844f0f833e1e146e24f0d8ca20a143b64f0b9a7a354a784c7350ee13c1e0fe824e9e0b29bc29e8a709e0703a46bd4f0183ea094277fc253049e07e47724efd878a0f4c6844efb860e341a77cc7370ee13bde3b887310fa21cda77ac7150edd3bce2bb87649de31cc43b84ed187ca1d4276bced71da13bbe61f8d0a9ddb1c5c3b74eeb8eca06fc3c481c29adf1d5c3458d6e9dd301ac0328ee49dcf12b425481729dcb089c1168d069dc713f43ac4ee1821e1d5a76fcdc305c6380276ec0c1016a342a76dc31d0edd3b663ab80e9021d3b5e0b0851d0eb53b561f18dd106e61d8a769c15d02c61d74768c51f0eb13b3e3ae815502d93b363b687410d561b9a765c5470a9e39fa764c5c30b963422763c5d70baa0baa762c75d011605aa761c20f044e095a760c0771c5a341a5eec765037a) (ReplayFast.packedGroup 6 0x3f167e28fe89a7f275c7f44f6f9ede271276bced713893da64ae89769edb3db44be4dab92ba25f27e1c935128d36a649a894c9e7f3cfc6d44da19b4236a27f1cfe31eef3ddc6cacd951f973f2c72cce591ee73dcc7e2cfc51f863dbe7b78fbf9f7e3db67b68fbd9f7a36ac79f8f689f4f192c7d34f3f9a2a3cfa7cbcf970eb935066a08d3e9b3735046cd4d439a82350a84ccd4121313f8e6a08fe29eef35047bb4d959a8236527e5cd411f9539666a08e589ee735047b94fc59a823f127e1cd411f853dbe6a08f6e9f7f35047df4f6d9a823db27decd411f7936ae6a08daa9ed335047b44f3f9a823cfa785cd411e1534566a08d14a157186c30450a98c36176a853c61b0a89429633b8542a14719dc23850a18cee117284fc677096942761548196a1370b540c54d47861e0c326a1cd431a8d42666a188ce9b37366c84c4f0b9e16232a69fcd3f1195426669f88d09a2b34fc68a4d999b322ed27dbcfb71765425e6cc8bb29a6f2de469b4d5996f63562689cb791ab13f067e08b709b6336c45b84fc79f8e344a7f8cff11a2542567e38b38a1273fc459c4d45958e35127f7cac71fdd42465628feea11f2a64557508d952e2aba7b5ca9915613f3e54b8ab09a5734ac53f4fe19fc229fa7eacfd51f9d3ee67ea8fb89c3f387c7dc4d8b939e279a7dac9cf13d1345e4c38d169a9b35344b74da79a9a25b26cecd9d1b4d351e6a38fb49e173c2c45d4d3f9a7e22ea6c8cbb71775363e3fb8d8e9b271fe46c74fb38fee3eca5efc7f91f653dc67b88b6e9f933f245ef4d139f922cea6cbcfc916693dd67ba8b3297bf3dd459b4d3f9a7e22926a1cd3f1a853c2e69f8f0a9f6f2e8c7db4d9997423eda79ecb9f1e7934de5c18d369ab32e0469b4d3996fe34e27e0cb471f8136c65a28fc09f8f2bd47e34ff195e63f1a6a2cadb1a893fbe56c8d449b7f2b5c6df4fdd95aa36fa6decad31b793f6e5688dbc9b772b3c6dd4fbb959a36ea7f1cfe315413dde7bb8a889fc73ddc5424d959b2a29da7bbcd9514e534ae52f8d2a9fc329746954d3594b634d27e6ca591a6934ce52b8d329a5f29546994d3194a634c27e5cfcb1a5d34b65278d2e9b2b36546964fcb9b2a29427e7ca2b1f9d3ee65148fce9fa3289c7e84e51944a3f427e9ca231fa5396e5108fd29fcb287c7f24fe7943a3f9272cce591fcd3f7e50c8fe69b2b36547ef4e599b2a286a7eaca031fa9387e5008fd49faf27fc7eb4e4793fa3f5a7ecc9fb1fb139164fc8fd89fd727dc7f54fed93ea3faa7b9cf731fd93fa64f88fec9b2b36547f44f7393e636566ca89d49f8b27646cacd9513853f0e6ca89c69a2f267c68b4db9933a36e2727c99b1b7136de4cc8db69caf265c6db4db5932a36d26d9c9931b693dbe7b78db29daf263c6d94d959b2a3b5a7b7c9911b2b36544ba4fbf92f236566ca895a9edb257c6cacd9512893ef64a48d959b2a24ca6d5cd95126d36be48a8dae9b5b244c6d64f699ed236aa6d4c90f1b5536566ca8da89ed336544884da791de369a7dac8ed1b4d36964758da49b4723a46d24f3f9e7e368a6d0c8e51b4536566ca8da09e7f239c6cacd95119134566ca88cc9a87350c68a4d9b9b3634526cac8b91b2a228a785cd95114d35066a08f0a9b832efc6e04d8f8fca363a7d9c7e71b1d34de69b8fb29a7334e479f4d379a6e3ed269ccd391ed13f067e08fbc9ee33dc47b64fc19f823efa7b8cf711edd3f067e08e569ee33dc47274fc196963f027b8cb491ee13f1e7e38fc29f933f247e24f759eea3dca7e3cfc71c893f267e48e469eeb3dd470f4fc79f8e2c627e4cfc9162d3dd67ba8b149f8f3f1c72c4fc99f92396a7bacf751ca13f1e57d8fc69f932be47e44f7595ee3dd2696ca4d1a593f3e7e78fb89fa33f447e54fd39fa63f327f2cfe51fc13f9e7f38f769fbf3f7c50b8fe29fd327bc7f44d179a2e3eea6dccdb91fb536de6db8fdc9b6b36d47f74db39b663fc276bced7131a36c26d4c90d1b5136864718da09a7f34fc6ac4d959b2a366269fcd3f17bd36566ca8d969a7f34fc6894d959b2a21746c988231b21363e6c78d8b0ff53ac67588f6aa11707fc844cf9f0ec5421e34690859b861dba841cbbd177e37027d3c4571f4d3b5676a87509c47388c3b64d6b812235aa791cd1f1e453aae1d887509f2b05347ca4edf9e1a3b7a71fcd1f1c7d359e6b387669b97372c3b64d559aaa1dba757ceaf1d5542060868756a0ff1a143b3507d9ce21d72731ce631af1315662a8770a0f7348c10650799a360182687cd0f006941de0a0875aa0eb347404f5073866e1dc2838c5170eb541be296875ca0db126c3aa506b8d0a1d9a834c50f0eb5419e288875aa0cb067c3b1506385d21db2830c72f0ee1417e3968770a0bb108c3a9505b804e1d3a82cc0230e9d415e27b8758a0ab1b7c3b650538dce1db2828c5150eb5413e27f8758a09b13f43ac504b89f21d62824c4e50ead411e2718756a08b107c3a950438e221dba6c0cdeb1b0141062ba8764a07f34a432c503d9a360e8a81dcd270c8140e669085bea06f159c3b1503586721dc2819c33f0ee140c62b48762a05f3494318502d869a1d3a815c7130edd40a60858756a04f05b43ae502582e61d72811c2ed0ed94086178876c9c0338043b6501f8dc21db280ec16b0eb9406e0b8875ca0330c843b7501788421d4a80ac41d0ea5))) (q (q (ReplayFast.packedGroup 6 0x3fd4706873d0ee1476e8ed876ea26b44d43a94bf397e630a46a38164a3db120c23e8774a3d71bbc8e651e985ee0c92623c7710d5a418262bcc57188d479e3ab82af1dc147963ad90670f9e41a28f1c537205d392e77e8d090d6a392a8f0cab50ada2aca6cec77120e640d462082f51a1546de8db84b70ead35262978ff6980f3eec6dd90ada31a42b25e9cbd3180e1dca6a6c5f30dea3bd27fec0f51ffa1d6a6d3cbdb1b4e25646a689410f4a250a6a1d10d1a86238446f8d491b394636564918d1595477e588908b16252f6e5ed9185a30a1d3c49880ad125d46163aa893108b224ba6a6c9531a99367684c8d9ca24b44948c28762a2370ae488d514ba2961d6a65cccb9196a3c6a8eec371201d476e1578e28a3b31ab46e351d781aa1e3c06b51d58d5641528e9c6ad1f5547463d59020a39f227c87e88a0a39b1dbc6ef9018a397029408951c994de06045384e3b82fe02bc71d51c780da01c4683511b81520a0488d51c59ed23b5a8e1cbe91d3d47063a7817b200146fe829872720fd436686c8770a37b198478451bba0ce31fc8284c8198fa320471c51b99bf633e28dbcffd096e35ea8dac75b1c1241428d9cead0fb2385a8d8cddf1f113dee7698f7aa35f05f43b151ad8eaa1f3483651ab8982411a6facc4b1f5945fe13f917e99b7336c39087251be946a607891a7814a35ea8d2c753070a0eec80a51a38a12402a6f0cb751bc22dca84aca9515562b047ee8fef15e242548618db114f22d046988d971fce2bbc7f68fdb13b62af44e48aa71b662a3c4bd8a83150215547d851938bfe464c3b251a195061e9c540519f94de061c538519d8eba466e0aa901aa333052480d5197918e100c462512b9fce25ec8958feca32b27244ed512ba256276a8c9c1cf231d46465978b31047608e4683518fa2d217e4127518d956a1eb4559518b8ee2343474286bb1e114626242847f0c8a192c6864d8f9f660d0c6c751878eae029c63a518594de14ec53851838ece3434742864520d535f63b2874f0a7a35f28c0cab5156606d40d48772a2ff09ec6854cf999f23bc286ed0dd0eb533e667c8e0aa2fb14fc817517b9d0a1ae477c517995060634540517795162a8a8bac52f1ff13a3e747879f010945ce7fb8d08a2d7276c8b55171829a1dc28b7cab503662aca8b6c5210d5a41328b5cfed1fcd459e202916698873a2c6218d0aa2d338cc300875304361d92860cd2d15522b0c7ee8fe9154a2afc86051679d820fec6908d08a2cb190c83551638a1a41b28b0cc9709653e9e6928fa6a2bf190c3598eaca2bb1dbc3778de2a2b72cbc3058b30a2b3314480351578ede3fd46f1514b9c12452c686515581da35ea8a9c6ab0d523e047049066a2a31aa48294f7b9ef61dc289fc46d227d3bb6776876ea29f2ad40d78ab2a29b0eac1de8d08a2971d6c7c08d09099641c28a4c7711c72419c64890d8a28f31ec6628d08a28b250c7988940a2872a445538ac31fba2bc484a8db11682365c5778fdb157a2afc55a8ab3154606bc5458d07150606445404dfb99ba37ea8a0cb2f166208a41178d06a27f11946864eed8dde3bb289ec0ef01d241a289dc0ef01d238e289ccf490a463c2289bcb751f522dca89ac5f30bfa44c2899c7710eda1aac7a08e16a2631d4c6848f8107563ada897c771029a1d6a896c40507f63422891c3f1224544ae6d989c8a0af415c63d904ca253344c84b512787ea0ffc3ba512594de05f4538512387ee1dd26f7c75919c61bac6848def18ee412a890c7590d6a332c82b511f8eb23bf468484c7209d44766ab900ea23705e471d5119891a122c6864f0f9e1e1d8a88bc753070a44561d790149e3b1d942f8838d0852338478e51138ec60e141c6874f0eca444601e8d5ca20f193c8834fb192e63ec44b84f578f0602ac7ab510f9ff60da406850138ea617c466e9012a21b207c7fd8820a21726fc7a589c0a2130f041e58d089cdf2dd47378b72a20f3c3432680cf1ba21d8a882c94301862502881c231039a095a880c3b706d6403a87fd00321fb01cc0378d06a1f7370c3438e28a1f3231c03a88c4a1ef2a0c0c78a80a1eb3a1478a4c8b991a322c82850f38896115c7424d83991a32248264dfb98ee37ea6a3cd471b0543c60608faca1df19343b14d658c9a3592876cedd1cc943ae3568f50a1d33bf435a8f50a1cf2fe462350e58ec60dac2998cfaa1c703ac77050e19d0a41aa788c6791e21437e59790cf16613a065ba8e8116e539de73b874ea1bb343425f847f20a133de7528cf71c2d43666868e8521b1436e3b685d51d2143663548f089cef0dac73b50cf8c2a433a611cc231c693af6140827d1a1540b6816853d1d79435e5ba866b16e53af675e90111ff63a2a86ac2550f52094a869c5cd1a113d7e6818ee29a8f351c0b34f339e663d7c68550d18aa615243ba50cf8c1e3422866cc291a0d432e1e18d08a19308cc11b8772a18f2ad42b58ab2a1872a5454890912185431632186a90dd1430e5558aa715822af47ee90c19fb62bc457790951b2e2d046d850bf85963a7285ece850ee142ee17c87711d0a3c2285cc03d0e9d42de17c87709ff700fc7fd874ea16b0b2c7cd50b39dca375412a50b187061dd27f1cfe3157542be54f8abaa15b2a7c55b4fe994ea2a1a6cacd95151934b653a8a8c9cb339646964fdf9fbe34b27f5c9d71fd5) (ReplayFast.packedGroup 6 0x4b3614187630ece4b3469482f505fe1dc43ad91010e9e029c032811301da1d64290918b19da46d2966c27b22fe3eb407b92cd02261d3c03191a4a5d34b3c26e92d8a59b03dc9664e2ba5724b6c3ae868b0ede1b1c36c92cf09ba13648ff90251ef64b647158e21189e3b5497392e3015209fc06752e781a2035c972c0a122fd4b8e76e8f3120994b8670a9014a5bf0bd47d652dd84fe3b7296dcf770ea94b6671992d79bce087480a4f399e72342a96acc4b01a94b4e54e91a1153533266648ef0a5a31d6c67586f323694b3e9678e0525724072967c76709521d52966c06502254b2e3b782191c514b263b791f90f624732963ce050a563dec80d52c58ee21ae4308867320bd4b0e24a90709f1f1d6c37a8f8ea16b1db40fb90b4a5830dac1b68763257f0a0c06752bd822648ee035923a9c0b38143a852bb9bf6382a95ccd9f0ea94ade3ad8e091f0241c43e99068a56b382483652b38ede47e471092b185f246d2957c7531c6647ca6acc7510b8a0f4c80150959eba425267cccf90eb540b61c4902c9ee33dc46ac4bdb97b625aa903cbdb12d1350e6a19206a55b11643a780b108aa1d5a8b4d169044a1dba702c43d1c0a1d725f9c32b17e532266798c889e231b3c7884f999f321d4a955cf850ead4a169428770a49349243a74e719ce21d72906c4a90eb935366a6876ea3ef47dc3ab51a9a3521d5a8b6d16d0eb143163a090c49c1b3dec7065087a10e483288dc29922354aa617e8324a54f1d6c0a682f91e6d4a9617f9018a54712fc80552a18dde38e293fcaa3154a49fc54e529f8eda2e6c3458baf212d3e3683390cf1f194a766fd905ea5371dbc94cc73d1de94a5e3458e1b1f3547763a883b11d924772942c15f25094a5614181fd20c53d768cf8f5d0ec94a4e060827d01a54a3e125928f0ea94a463a9843720294a3e6cf901d09521d9a70dd1ff1c354a367ba8b42a5171d441b58751075e10dc80751d3a3a61db2944c1fd0ec54a1e4df8ffd138143b68768758a50b0b0c6ec52839bd60b7c70b528186d60dcc731527f953646847f44c899a1a3224646904ea4fb32d481b504b8eb23bf4825527ba06e1f547ff51c397de470a901caef1f8d33e667c8e0b1c121aac90152799c12419c83886f3098a343293bcdbf1f8e2bbc93acfdb1b7a463455c52738d6241526ebc0dd1bad40b62258341205949c61179270a1d743ac3ac52718452433c68d8d06a407419c8dd9202a4df1d6c3779050a4db1d3c3b18dc520ca05f41b68f1a9b9311446e4526ba27e3b8a888d1110ec542263b6908920c549a65f48d06991333cc6448d0ca4cf4134668904ea4cb1d441d9900318b6403a931c76f0bf23bd286cc7710e8243628a4d1490e821dc260cd0631832408270ece1d0d164082930cb431c863dd292fc2b503f608540c18f22a4bb02440459116a38b231c46291971d821d6a6ebcfb12466375a7f2cfe71fca285469f924f238938b64638e2d1189496e59f92599ee22dda92bc74f1b26005c5ef52099a321dd26d6cdad241149561599020a4a7061c3a75251942a142c509524f92e6121c4b85239954e3d6c5474fc795e23f1c6cb9238a48f491c541524d87663422925ccdd1a123324663903aa49300e4006905aa48f15545405245897e34ea921c5d50ea14906107822704a544767fd911ca47f3b7491ec0eb1ae544963ab8451077640228cfd19f224a1d3a91dc0651a0d48e65a08db0a46f250c89f8940a46b1d5c22883bb201548be3ab922f1a19442e4df89c12216130c3ad523392e625c4918c48701be1d6a917cde5097e4122916c75b0d6a1acc7c08e0923c948ae3ac904f0fa2412a914d13d1d3d489e16490209f1b33e47c68ef09cdb1d4476887cb1e6943767bd8ff502924374736875aa44b2d046ac8b3f1ee1488e5f68d72a4431a6c77e521f95061544540521d8eb212dc827521b83fa3de27a6c3c71e9948661e98758a42f1db40fb82c11d3948561fc84011d9143f68ff82af20853d361eb8f4d21f93a867508766a427461c3a752118b86172c63b92051d92338c77a520fa02a481475b514d9c2a405a62bcbf718ad395672a8753229a44c42fa90149c7f0aec71f520d9e1a0b8c752520b8ee21dbc17a8dd9189a4062837ced302aa41ba6d7c76f05ea0a5c7304d178b1a162c1274f7789521d9a886c7710d5618543778e0aa183089c12a5101a2021d428efcb6d23be4302861cb6d23be430a84ad1df16da42528a1d1df16da450a7e4d1df1f9146168c2910d1eed3f2e8c2910d1f953dce8c2910d1ee53efe88691851f7d3ef68c2910d1f79369e6d38d169a8344346a04d9ba21a366a785d10d1e1534568868d149edb44348c28f6c9b5346146d44f3fa21a3cfa6a1cd431b5d426688690989fc746148868fe29fe3477c7f84d95a30a44346ca4fc7a3be3f1a7e0cb6d1f813f0e8c28fc29b632db46d84f7196da3dc2849d1df2125365e8ef8d969eeb477c7ba4fc5a30a44347e24e59a21a461472c4f6fa21a46147b75209a30a24e2903d18512752f6e5ed895497fb2ff46854f278e961d343a082551e4e406a902cc7724073364684508984024222900c6ad1dfa3d428ffd087056e1db28fec0110ee547ee6cf8754a3f3370c3828ddf1c4147de1d89046a3eb149428d9026a3e71d4c7c0905ca3e31db42e291ef8d6a371a6a3cf7b02aa)) (q (ReplayFast.packedGroup 6 0x1d9a890d12120ae3422984c58b0ec535766f58f0d0d9a40828acd1591d754ab69568754a5f31d4c80a92f91d114bfe80a8cb7241d345e2c38d1704321d928d8c3730ea1497695c84a92039370e5458fdb15522af2842cf0d0dae418a8ccd1990eb9386e70d9084a2571d6c509924f22554bbe3a985f71d1d4c06980875325de1d740458dc29c9705547258758a5eb1d6c70492f523694c0e3ad8771254e0be462b8dd89b874ae4977901c9bf3174484585d50ec608646fc5301a6024bbc95c901ca6033814980876525de1d74157876d0206041415d81070572370c981925d0116490c65887631d66407c8d892ff1d6e47043aa52ff8eb233647c08d090eb6346c1fd81491d360bfc1808edd1a0e308c6b451b18eaa1d743b68eb3203e490c3b18cb1011638148e091b109d23adc2288cd91f024bfc3a78d090ee200f41fd86ad0ea2422c6ae930925e5407e1d887509d6717143a851b189ae3e628e0cd4f070a42e685c91c0a5ff33647c092fea4bb4ae492e52b19bbe4ac292ece0525de1d74157876d020604140838dc3204a1d543b3925d23621dc48838e00a36338140aa814d0eb21d6c25b875107623b5427491b1019d4976980876524ba1d5414b92ef1b860abc082875d1c0a40943b68103020e0ae476f877102aa05343ac875b096e1d441d88ed509d246c422880d71cc63114759525d8eaa4c0c70292ef0eba04141578dc30ea20ec476a9003201e4974067847b089e380480f84e90ee213bc3ac81552049497671992ef0eba0abc3b68dc31e1a3b7c843901f0ee21c348128edb1ef605540a68ddf0eb21acc27791b508a613a2981c76726021d94977875d055e1db40828107260649743aa53039b860abc083810502064bbc3ae93010eca4c0c3ac8f8b0eda371c35a86ad0ee240940a6875b096e381404587510762405476a900f09d247cc6a783471fee494c8004f8b9c0a1db40b4875524ba371c35a86ad0ee2022c8d287510e9e0ec476a901520ba353c80081871fee4bb47c084051f154976702808b248646943b1874f007a47046a7901507621d42981ce0526021d94977875d055e1db408181050576041c6e1808b0ea20ec480a8d4f0ece374498181690eaa49743a78e6b24861d8c01e91c09cd71d3c3a88dc71daa400c6f5900109ea061c74f8ff71e994c0e1d8905d0eba1db48128f9702aa1d6c3b891f30e8217348839302a6034c04977875d01164ae4977901c9f3b1d047ce4dd18ea21db42e2900319a2371a97fcd0907f61d6c0a682f91d353e2e7c58e9aa6034c0497f92ef0eba0abc3b681031b8637447358e89260a40542fd85f10ea24c1c2e28e151f020fec984930325724092984c75b0eba1b2498481690ece3a6c3a090b6a6131d748128f971ef637ca983d003203e33449025305871a1d52981c76d1d4a3ab42e285cd1f021d6c7d0c149029a3e843ac4e6b87621d426e8d2ff055e1db43b38f0d020a1f6c327864d0ec6484495c8dd1019e00f43a8874f0b8a17347358387241d4c0697792b920394bfe9778e052572407297ece151a9147f63a78d7917aa47f25f4cbe91d354bee17b82111db534166829070a5f317ec7c052f79af21e1482c51b3a3661db297acce320e149a63278eac9ba3421c6e84c1f9856307c93452f39e1a3ab2977d2ef0ecd4bc676e91d6a5df12a43aa4dd19ba2033a6fcc1cf049d3b4e0b08ed30eb2149c3b84dc99b921d5a8c5c03d257d46c6956844f1af54b369668f30a1bb1dbc17b82111c4148461d88750a4f749ec3b14e6b86da0edc7544e8f871a40528dcc76d05063a72974c7711b22435c894516983fa1d8c1b88750a1630dfc858505f8ee2382c3ee905e9c6738cc8b487529c57004c3b950cd983a43328ffd1ff09ba4b3c71592e92372422414187631d1e39ac80a8eb70e121c3c3a887c724223aa2735d2e923fe137496792db1c5632cc8dc908905061d8c74784d91cd617cc38187510f8e43747648ea9078a1d6495c8f969cd7422414187631f3e3e6c6f587670eba46e482e8ee71ef61d443e385c31d5247cc6fd8c770eb634240a68ce30ee21cf47054e8fa5b61d7404592b9203946e63b792d91c514ba696784dd1daa4ba2720cf871a11358e2f991f2a1bb105c24a9068a5d31d9c974876f21ba1c04384869b1c564b6c96784dd23fe358c720921b0ec5358e96784dd2005390639e87710ea244043a780a71c824ae40674e419c823bf41e98d631e3a086c8dc4e418eba1d640aa8c8f204a07ec0668f4d1c81358e77e83d31e3a46e43ae808b1ac6019c0258e8f1cd546e63ae91f30eb605348fd9024a1bb4b6c974876f0d321a6c96784dd09b243743ac91b90be64bb63a88efd200546e63ac92cf0ede4b6c34d84dd1dea1d4495c91b8a5d70f3c1e48e7aa3733b1482e900319c63bf286ed2b90eba40947cb8f7b1fea41bc86e8e392372400a966cd29227d4ba671592db259e137426c91ff25d238a47a791f9064a1a6c34c870b259a408497587670eba0c9497687711bd63dec8d8918b1d0a0bfc0a48df923f64b9a976cee70eb94bae3ae9021064e3b9c3b352cd8eba1d9c96692eb0ee20bdc6ea8f9b064e3b9a975d2eb05ee0ca46ea8f9aa5d71d9c3ae92eb22fe347474292b91dce3b147bd905d200637ec77852eb8ece1d7417f82fd1baa3e6c8c58f7b1dcd462e8da86611e29) (ReplayFast.packedGroup 6 0x46448a14da39b464c829d2d14f1f8d3f0e3b18a13267e25949a6875b249e25fc6dc934913c6391c7288fcd268a366c6d19321129625844bd8db72696277c7228e5b1a5e4d1c8d08da71c3e3f8454d908f221634c49a88a9126e22a9c7ef8ac31a7e351476b8f691f8636846a088c7118a10242039332a2874dec8a18d0aa6c34d847e153a3a6c6276a9cad39523bd45de93b91771a114e86356905ea73b1d8c7ff939d20614e7e90e8f74a73b1f0c9299000a737037468553979b424e5a9cccbf11a0d4e569ca8fdea72f3f7c7e19395a6ae34fa9c9d3211b46369447091971a813f6e7ed9342a72336847e1530f8ee20be498751c3892e47928bdc77108fe45ec7044c2b9856470c683533da67a1d9a9bdcacb0eca30dc8b7913726f54e3e7e99364a71b227c7a688a0a7173b9412b5389830a40029c3cda72132368c9908d4312ca4d34727934913c63ee47f08a951ed635046d08da912c23f0c6d58db326a6276c7f68fe71a624d445488fc7155a2ad4559937103523f7c9b98d3f1f7e3b5a6d6cdad0ecd4dd67b48d311dae4d4469f8a911fbe4dd29c2cfdf262a3f129c1cbb1210548966cb8f7524494e064b980dd12e14dfe76e8f5701a93d7e7af8f08a6fb4d4c4c48db2a6f73f1c68953798df246d29bbcd071dca07d412b5375955a4dc29b9c74f17be364c00780150ee54dc66968aa924fe4db6561936ca62b4c543a750e98eb243a4684536fa21634c29b6cd4524ed46568ca8758a43b3eec9a74cff9ea233fc90e536b9fbe3fa29b4ce5b26ca42529b3ce5b26cb34bc9a3511992e644644b853338ec62a6c7ad9332a2d736cc698935322d54cce5539334a60f4c1c69692d315524cca9b1cdb326a54d6672d8fe71a5e34c49a39358a6c335046d04dd792e6375c4b8535f913e0f5c450535d85863a729adcd3126a13b4601e8ffb0ec63b247685359a6a23f1a734cff5029a39a287cd0f911894d5e7b48ed6a5ef4bdc3a7521ba4361db29aac76d03fa46e26c5c7591dfa1b047a851bd8ee246d435c91bca3bf34b4554927f157a49d455c93431f76365c9a78b411eea2cfc7b8cb7d1ee136b66d6808b24ba1d528cacd091dfa46526d6c75d09521d52895c4a70ea9465635e8f509ebb3d748ca510ba21644aa93fcf5d24fd4c869908dac9fcb442c7f253079eba4c1c8ef5095a2164c1c84a5143a60e450a8c2d10b26423d748c24fcba2164c847e54f73a2164c847b94fbfa6423efa7ded3211f793db69908f6c9e7f4c8479f4da1a6423682695cf5d1a553f8e7ae910b26423f8a7f4cf5d1fd13fc69838ff09b2b442c9908d949a5b3d746965093a60e424a7e2d32122163f1272cd10b264239627f0cf5d1fc13dbe990910b1edd3b5e8858ed69b4f369c8858d8a9f6b442c6d38fb4a6a7442c4e453519eba29e29a7d30715d92f6e5ed89829a87350c4a8534d97b626129a5d10b13954d2688589cca68f3d7453d53459eba29f29a1d30715dd4d069838af0a67f350c4a7533d96fa4ba299dcaa715164cce5619332a4471d6415582ad21da3b749118d06a623028c0558d0aa2ef487c8bb51d1a3a23e6a87cc8c721f24c426c4ce1b1b114ce62e785d31ef21d8a824d2ad014e41226e1c7710a421af482f531b8eae1a2c98d50c388ae112c6864e5d9cba1dba7e3d307152a2a445568ac11fba35147e390c315de4b4c6e15337858635ca611cedd184635ca99aca8b26672a8c93bd30724ed49169228756980f42bc6035277957e49da998c753071a4112780c22d1e01480e79491cf0eb13c166a18da717b6442c7ae93071306393c4e689e31f6a3ee47f0895912a225944bf8e571396277c7eb8e511f9a29f48478da912c225ec6d989c913b63f6472d8d2f14f62a54555919f1fce34c453c8a91154e2b0c6a28f05151646345519202a33f442c8cf532f8e92498a782cd4317b6369c9838f5d2216362c4c18e4f139a278c7dc8fe1211a25644a8896512fe395c4e589df1fae39447e68a7d15262aac7f78da912c225ec6d989c913b63f6472d8d2f14f62a3c5538ac31fba3f1c5778fdb157e2a8c5458a791a623f9c8cfcfed1fd627ac76b91051f863da2903ce090aa647b26d3cbdb1312369a5edcd4317b6253c90391050eb1481e6a18bdb129e481c943cf2112b1442e88592870ead3d767ae8763233e3c143b2532d88a61a448044f1b8e9e0dac29c8f1aa657033c709917e9f3f1b647cf8f9aa6533d34732532788f24c967fd80ce9c4f389c3b75323839607443b94d439a864c864858e05121147266cd8da31b4a237c87c8d40a32b4c1c3ab910b13a225ec6db89cb13be391472d8d2f14f6430c53c8d311fce3da47f68db523293c1678291c90e9d47de3ab84b723ed4c7e2779002a63b1d5c1d89008a63712ec82352a18eb6148495051cd8e0a473298cc76f0de63bd298bc75b096e3e0471c53159b2600645ef5313a43e3d6c2b78d08a623102c3ad51a1952a2aac5568a9b23422a3a97ecec925fa342292dcd971eea2d0492d530f8582373a986d259210634e479e8bb0a25f1bd4376912ea6170f1476452f39aae4bca929c53b24a5480e55e8ab91b7e36f49014e8f8ea617fc74750b7a5d21d9a983caeb1d422ba291fc27f0eb248fc8bf5305a0723422735cdeb0d5a3a72984c28326113e2e08993011af54bce1d88c74a0af0a5c6855309a612)))) (q (q (q (ReplayFast.packedGroup 6 0x472e07b91caa803386c9809008a7fb1d8c0fc81cf02ee3a2a9b0c8b70ea23fb47f589ed1dae3ca49b08f689b632af47b48fdb1dae36c469f8b411fbe4ff47e44f07839e3c1a9ffcbdb1f6a387c7f089e31c8e39449e9908f2132368c9f0897f1cae277c7228e5b26ca2a545558fef12962b243b288b70ea22a3c5538ac31fba49dc9a78aa316822a2c6cb935b1fb63f9c55e8fed218e276c9e593631a8225ec9c88962a61b2df459e8763153a43dc5538a8b157a2a8c7ed8ab9243a3f245a08ff1267a344c72190971eea4c329c4c74f01564e229cdd23127354ff690e927f157149ee7988d25227d31e663c8bde999f333c93d53fb8ea23b5401e93e4a7f3422c8b4900ea7ef2df469c53f585061d8a90ccdeb05863d4490c8df09cbf1dc41618ea2a7e74fcc3a850c9965e43245984f658b0e3d928afd15f0ed92fae5f58e5e9be337c43ac53f3a0061f1c75453f1a74a4cf29f7ccd127dd3d2e7a5875aa7df31ec6844de1896e411a696cf9b219a09527b6d0991b46252c4b08f6d26c6276c7df8ed71fd63f9c9ad8d3f1fbe49fc6d489811cae277c7228e5b26ca2a446968aa9157e4d344f18e471ca24f4c6d38e1f1fc22a547b58aab1fde375c6f053ed8ede1cf48ae4efba42e3bea620d06318823e6a9f5cdd51d394a5694a876ca68b194c9449344a7d31d441e283a71d514c3659f930c9bc337848c28dbb1a253b166ea82f2a727284c99f934113c6391c72893d31b4e387c7f0875b249e25fc72b89df1c8a396c9b28a951ed6366c9c9894b12c2442c9ad8a91155a3fbc54d8fc3154e238456183f326654bf668483b325f9370684b8f44a67b4cf46e050b7a16e3702974d2e91b813d167a28dc09b2336446e05279a4f21d6a8cfd0af1b7a365c5a0919f1ee14f9e9f392b91d894f9e3aa84a90ecd45963b38d0d1d0a45929f2c5d50ec536568c28d95154a2afc6dd53e392fe4d329f0c94b1a854f7e3b786f520554cee5498e5b1fce2aac9b2935b1fde2a3c99d53dd85ee38829eac74f014e033a97bcbf125ed36ee8578dba992325cc4b8923327354aa614b92a89a073a146818c911dc53d9e7b38756a6a332ec7fc4d319e7a3662782d1ed20d94e7e9cf8f70985b30b4803519f967e42b47ba4e419c1a3902626cedb189a3762903d207206d49fe696927ea40f481c2a48e08a47b02d491e53219ff6403a9a5c36b201d4d264bd8dab246645149c853479fd242ba9a2cf0d0c9e418a9a1c2b320c536ee6de8db116823f24856d21d215a36ea8c8cd0723224e92727c2b51f3536e670d8f0d0dae40827e0cd97243a4a3694690929fe33fc47e05093a1263f026d8cff11b614d3e8498db09b7736ec9a7534da69a36e25edcbdb1c9d4d069a68e4e9a87350c4b34da99a86259299fd33f12c93cfe79f8da89b4336846d44dbf9b7e4d026decdbd268534d669a93449a6734cc9a34db99b724d22727ce4f269136de6db934a9caf395c9a54da59b4a4c82936c4a72572035a959ce1b256533e667c8770a6f730c49bd502da05a1d3a787cf0f24d94f169e287509b1732ac6c54f859f0a1d5a9e0cc33278135166a287569e073c0c3ab535da6ba1db27cfce1b1f3d4cb69968756a5f74bec3b7519ba3361d72968cce725a14b061b492c0a2c34ae48b0516ba55a116a6eece1b1bb947267198606a65f4cbc3b75327a5724c9a8e8d1d10ed9421670d9084a593386c9644f4f9c663d3a6c3ce1b1b0d45e63b18a9d22f24cea697c5c10b8e34227e6cbdb1c9e4d244f18e471ca23f349a28a9315564cfc4b2897f1cae4d2c4ef8e451cb634bc9a38a8f154e2b0c6d38fb91fc2423c7f78b3d271a4d4c8e4927726422a8c4a5916b15154d4e5979271166136ce4ac933f12ca4d34727934913c6252c4b089811cae4d2c4ef8fd712f636cc9a989db1fb23f447e693451a8236848cf8fd31a5e4d1c54a8aab1b4e3f547f0908f1fce3c14698917926a2341c54893711a464f529edccd120bd4f369e69202a3432aac8d08a9c9b6b36d49a953d99e923be29ebcfbb1a723cf29eacfdf1a12363c7b94fdd9fba4d029e9cfcd2689408e3b6827b20454db6551936c9b1f363c3a753d1a2de3f1a92dd2cd24554cae709932b22fe3d5a603c0a723153d8e4a1894108d23d8a93ad275180e496a9e7c3d71a114cd654a8aab1fde44dc6898a9126f62a9c6858ac321ee4cd29e6cd1f2797227c450935f078e34229e4cd251f614e8e4bd93a326e94f1e23c900ea78b0d8c865900ca6df4dbc9a850e38142438a9e0cc3727813c2e45b8f0aa7870d9c7a453c181424bc28b5c96122d54efe3b885211e2d4ec69d89344a2a31db43219150a14f429c353518d819e475c14092cc9a8b02840788d7a9fdf3fbc6a2918d15814e963b28acb27494ef66818518a2ef437c8bb4ebb9a9e3aea9ddd3331a2535963b685d51ac94ee64bd93629f7734b493f8aa9157e2ae493a8fbb24b74d0c9a7925aa0470b1c81150cb87a2432a9dbc75708a24ed63459008a76744dc68e8e6ea48b1d5c2249244a6533bf499451d58eda17148ea53758eb6284c88c8fe726e94ec67288fcca2d74d444bd916aa7474e8c7f653979a824e5a9d7c64f0dd14e7e9cf8b3ea75b1d9c2538754a7571bbc38d53a98eca2b2c8c08fc6a74f250c96689409e672ad4559916f036a06a4799514395963fbc89b8d130eca) (ReplayFast.packedGroup 6 0x38142fe85f30e8e193437494570ee205543ac94558d6a493497654579ef61d4470285fd0be61aac3568d09249a1d649f9814928ad51ce92e8754a7ab0dac8d893d4a00340043b185d50ea140068458e190eae51c42fe85f327ce464c7028eb30ea24934800875528e63e646c38eb71f0251543ad5473870a029c3a754579fea3e1a800c75528e217cc84591931d661d4492692431c0a38643ab85fd27ce40047cc8d871d6e3e043ad9455a8aa3b9c7cb8f7b029a515a800c5ff0eca073c6a783850e9e05ec01e94259c5e1d3c2ff942520013866a3885ff0eca17f42f98e3327ce1d1c70c8e050ea236b4a398c3f1c224ab49f78763039e4ebc759931b1a114ebe80193af18f638daa39d47328e238643a88dad1c0a17f42f993e70e8e51d480192ed0eb250ac6d685fd204a3e5c7fa8e0d280951d6a3994711c321d446d68e050bfa17cc7598d0928ea13a425d84c10eb21d6c7cb84a90ea951d6a3887511b5a4f9ca3a8df7204a12a43aa547589a617f43ad8f811d6e41c424b8754a8e73dec2949024a1df4ab40674d6f8ec61d940bd911122b23af298dd08b0ec61d446d68765187e384498d92ad1f3231ec3ac8d4f1d520d1c3a7817b1d2e01048ac8e8b18724bc46b78754a75f1d44801900f18f64b04684874f19a24ebc8c553ef9c0a193492193f327de1ba270cce190eb637dc0ba4e379ba2342270cc17528e217f42f98f7b1c321d6425b8e37195a43a43a84e379c321d6425b8df71ef651c42fe85f31c6e4c5c27486f321de1acc6f28754a1df37c43a84e199bee3deca3885fd0be617e47198ff51c3243bc71b8c811a1143be3b887471e821aac88686e921aa43baa38d3e70ea5393e7c091489b6348cc8b78db0991b402464690469f273e4c19250f9a1f244b43a94da59b36368c6d28e4f11c151be331903aa8db3dec0a68f8e9b5b0ec46d653eb8ea617e49484c3fa63a36b66d68752a4d31db435692689c9f44b46a050738ee21db415f9073047a393c77250738ee21db415f8dcf20e60c1c61f93eaa64303cc7724f239e463b92780cf011a0d3b1e3a880cf1d8e4c82a35ccd125fd51a63a38766a8cf1d740aa9024a8cb3e8c9ef8efca8c7409408a8ee0a8c31d541c290c320d948968578dbd215a4892682cd051c712fa66538ca50ea249348074bed97da2fa29ccc76f1c52044c1109398a85f50bc3ad545f9ff63c3423d80cea8bb12a43b3545b8c2618443ba54599fbe39648cb8a149cc3386c3458e60a8af43ac3b852e18ea60e34970545589521d9a9dbc3bb276d514e684945199ba338c7055427a84e231aa27c7531cf64052a26c3850ea9319e8268c6721d548ce9198754a56b4ad43aa5269a4d21db29e8c76515964f429d1ca130eb644645ed89e31c8e39449e98da71c3e3f8454a8f6b12b244144b093912745512e2608d3aa893274c98089d0a25b231c89688c4a7ef1a242fe90429b2b344c9b6ca9315162aac9b64dff8ea60fdc6ff4d8fa67e366c6d1894b12c226049a689e31c8e25ec6db89df1c8a3f449e9936313b63fb47e9936523422a44a238ac31fba369c7ea8fe1211e3fbc6c78d95118a39648c29083a4fe2afc8ad4d37973a34dc84b908317624fdc79e544795522a9c9698a8aa6a7390c9a98770a88b1bec71c5443975e4cf279cc76d22fe3ce2913c76d22fe489c6855441892a419aa1fd4350ee150f67198ddf0e0e3882a1dcfc726794f769ee876ea0af0a6482b54058eb632048f985f31a1132063ad8c811f0e3e04a0254398a0e41b2a1bc38d0ea93fe61c68ff89b1b089c6c65435a86a1d5299bc0ff266d50d6a1a8f770eb950d63ac81551dce1d9aa19c7531a1217bc8f94d498d2635227a1cf430ed950c67fe8ee0a34f341c91d80f7234d50be3b782bb042e37a26cacd9b1b4636a44bf8e5713be391472d9365129625844bd936313b63fb47f3935b15222a9c5ed89e31c8e39449e98da71c3e3f8454a8f6b23423fbc6c783fb118e3652926c3a5249937a66f4876ea85b4d4c8bc514da29a1d4a9cbcffd096e40a28bccd9b1b4636a44bf8e5713be391472d9365129625844bd936313b63fb47f3935b15222f6c4f18e471ca24f4c6d38fb91fc22a547b591a11fde45e49b891c5272d431e65390c726a63f1aa15cf770ea9358e6538d62a853348c91d4d87a836483a8a6cf8122994b663b782f925b23882853d0a71b0d509e8b388c4a84b38cc2fc8257200e306c613923aa8471b647cd54218b860f4c7364daf8ea61d443a783af202a32e475b4f1f9e3e36ba946c4151d52403c658928c99733aa48078cb9251b3314902515b9fb642bc6dd921d167a3f248ad928ca83f1e2c6e9529ba5361dbaa0ec2190ec94a6e2ff929aa7774eec84b54178ec640dc8188365282d506e3a985fd07664052729c7530be6394a6ecccc5241d3f0655e8fdb1b7e2ae48a08fc098b33b7462b8c591bb1460e3b391830c9641aa88ac753070e4452a0cc753195232b41d291f2a5fb0f141e992fca46f48dc88287589f4717f47d154178b0a39faa0ac385075e3adaa09c75b1f02342437a9066a8230fe420a940f9d9240328d0ca9523414cde99b8758a81b084472652998be63dec8978f8f029a4a643b84cbf997e332c806540ba812342466991f2a81332fc6659002a80f3e046fd8cbf20055016260903ca807033c0688c3d1db9)) (q (ReplayFast.packedGroup 6 0x34e27bfcf7f0eb14c964f6875912b23da476b8d3f1fbe4c1c9a3909717360b0c6a9923f264936be8de876699271a2c9f387510d121d4ca5194a70eb21c0c3aa87570d0e4ab4053874f28ba0ebc1c28eb720da324c7cb875b256a140c3a887530e9e0ebc75b87591f2e1d6c7c092ad1b5e31cc1b18e7f28ce4b12a53d4a30e061a2c9f387530be61d5490687510eae1a247d194a7014e1d3ca2e83af070a35649768f990d8a52947cb8f510ece3b4c77354a78ea21a2c9f3875329463e8c38185f30eaa1d5c34386891c36529c2ea85c50d8a1d8c9268ea91ff6529476c8ee11ffa412c239918ca94b1d4c3ad8f8123ca125475b54a78ea24f9c3a98fa32006355c63a54a38eaa48343a891150d161d5c9f386870d121f7c70d91170e9e029ca5194a7294a3b649098ee120ba40546ac8ffd01e2353c6f7900325da37ec376942b1f2a40926f7c6ad0eca422c2ea91110ec61e3c0e78d6f04323bd46718def231a412aa53c75727ce1d4488b874f014e48343b894a71aae3564979814d28ba4092a53d3e70ea2445c8c3874ea9471f7c344868b27ce1d5470d87570ea2445c3a780a70eb23b64a528771294651743aa52f38eb64f9c3a992f323e552963ad875727ce1d4488b874f014e1d4c377945d294a4bcc8f954a58ea217149068751242640947069002a947519c3ac4fff8b16187c6638ffea94351743ae5153957e467a8a4c75b0eaa45248a98f08a2931d6c3aa8e850cb611fc6459149082e41b2a4fc75d029a409288ac7510d164f9c3a985ff222a1d3c3ab80a71c361d549798e8ea93b395c6db898b249e25ea6cacb7d0ece33b49238e6f1b29526e8d58d08a93351cc9d54e4f9c9e1d6a920c76303fa0a0c8895147a906451c75451aba3561d5a77fc1cf1dfe0854920540da81a1dbaa4bc76f01e604d473c82170422341a622c0cf188a035a6bbc75b096e148471c4f2192c2258c4ac8f2127213fce7f984b71aed525695c945d204d484e6d693e70ea6355c1d79212a9271d5c6d684e2a92343746ea548f8ee250ac95c9466a91b422c8b48e6ca9173fa48cfce43167a467aa2cc76f0e8e51cc8215475a55a4fcc75494750ec54fd68458eb30b864d749fa876c9a2b34549c88f691dae34fca2c548981c605648125385a3421d948c08ac11fba35049c88f691dae27747f68fe726b62a449d48d1323be4e1489b530b9b5a403c9858ea89edf056c04494849f8b42646d18d411b4225844bd93911ed236d48d08b7d0ece3b5c4ee8fed1fce4d6c548920926f62b0c8bf8fdd262a3f147ef927f26e22afc9128d13230a4ecc34c89d29a3334649b98f6f13ba3fb47f3935b1f8e344c5ba866d16e547b625b9430a6970ebc9a54e378ece1d6c39e8e372542359c1f991eca84350843a851efa3de1db2a43ccab194a355c9765485a57205d2869c7511ab2434a9dad3b50ead51d67fd9474a41b48343b34f279e4e3882a41ce05201d4d1632793450ed95206967905c9beb033c6fa80d0a5af38cc96b4bef80ca2fba858c7531cfe3a24822843121613d2e2618f4aa177377c85d51678eb61d4c3b78ef520ba3ac48b35077a476341c8e58d0aa2cf459c83b50058eae36b48044f018eae48ec8c34e739ce61dba626c7710ede0bd46265241a4823c026bcce1b0d163b6297bcbe725ed2fbe6a7811317e22fbc6bc8385200951fe6ca9096a8fb36b4274547b9b5a3e12a3cc9410172250aa3bcce519d648da904ca91288d31b668a8d4117be4dcc4638c6d241151d623b92be9c6f1d6c290926ea80b50143a9541188225042640c3ad19014ede9db8756a1f3329c87c531b8ede17e482153af8eb2030c2374d858eae3ff46c24db39b4a36ca8a1d1a12285504666c9410990332a464051a7a34e1d5a6c6cd8d0ee14fde9fb876ea21b129c3aa4f9d9f3a1db27b2cf650ecd4ce62e89338a553084c9544f599eb21db26c5cca51b153e1e84585d8a51b104494651cd9c364732941d08b250543e665590f8a50f36a494393e0a0df475c0678bfb1d794fbe01e8e131d7a033a85cc74f009242e2a38c03d0e9e0ebc3a85457882a354a62fc3fd28be4c9c62d877520aa0a0c6b3876298b7316c62f9038a4971d6c38186870bfa1d1c71c926f236a10547c083f907fa11f432186a90cc21ce49258cbf18ba12aca2d4e199ef6146c81250019c0a10d47674f7f8ee205547bf4f239e46095a63cd25f1dc9350e5ed89e3116e366c6d18d411b42350c4bf8e5713be3f5c72893d312b225844bd936313b63f6472d936523422a44a238ac31fba44149c88f691dae34fc7ef927f157e3f6c6cb8b411b4e3ee47f08a951ed64dc48ef8f71156a2acc59f81a9036a3dd475f921d01ae42bc7fd918518f240329a3d44724fe2afc7ed8d971682477c7b88ab515662cfc0d481b51eea3afc90e91d70ec62a6c90f9346a2c71d5495680a70e9e0ebc1c291631d6d51cea3990011c321d8ca2b942b20493866a398e05200238643ab94711dce1d52a38c75128e217f42f9874727de193c83787591f464bb4a2a8e6d0f82385c603874ea0df3dec2ff87650bf2073c2fe85f31c6605247fa906f0eb63e1c886913303fa095a7c3cf870ea14fbe7bd85ff0eca17e40e787510bfa17cc7198ea50dd207f412b94550eb205247fa906f0eb644347c3cd09249a3e1c8015455a8aa1d42a2bd4710ea2) (ReplayFast.packedGroup 6 0x45eaa58c43722f552be20c917aa95b10d48bd54ab8f9645eaa54c3ad22f54bce1d2917a9bdf0ebc8bd518d877645eaa52c40322f54b161fe917a9eff0fcc8bd524b87ee45ea8b0c41722f54ebe208917aa2d710548bd50a3880245ea850c3f922f53ade9f38eb6a02f4f9c80b509fa7ce40526c2c2bf1c3950c6a188756a8af42248074d63a2f64f9c3b78cab1ac54d0e13f934298bf400ca478f50986f1dbc34d8f7b1a8e2f5a664c36506de3d246648c989f6f484c6d682af0ead4f6e97687589ad738149768ed51ad64cac3ac4cbf967a4f42992d325197e4f6c8065325997e330c82f4c8ba116490c7cd4c4584f631146258c8a988b09ec1798ed527f231128d2d3e72349485690a917a992b45ec1c6875499173b5406c4ff9a2f63fe43b24bf597f22fd406b4ccb9ffa332a8d6d45d2049350ea3387589b6b4d8c6da898b249e3da2a35d3e728d6400a914d45d0ea94ca638794a2a0730a646854f4d8eae3b846bd8fa51aae517c8074bd7a7ce1d6c8f9870328093eee1b190cb07dd3a7e61c8d0aa7cb422c1798f9b05064f929a3d2c11ff64cac3a74f939f2638a2662d3e71d5233149078cb1202937669f38dd89a6b085c15d8e2898ef31fc63b90eaa41b38cc6ef87071db5462e26a8e38a91f422c70d8deb0d8a3e6a768d3e722f63a242008d52999712dc6e94f918eae3e443b74cc7a7ce237a8bdd3e70ea54cee99f934112fe395c4f289e11fae39449e98fb51f723f8484689db1fb24d8499d4daf894e1d9a834c1492909481627784eb20bd3a667ae933c9e0f08647834c93a8f61d5a87ac73d21e93c8e3b28f25852e0c92823cdad096e411a9e3c9891cad438687087669d6b4c2483553cf878e4f3aa53d2b927ce1d4c3ad86890ee21bbc34387df1c0a1d6c3b891f50ee245243b34e419ef6390288ac7571db21e2c7b3513da27a1a2c70d94a327ce1d4c2fc85f31c661d4488a87650eae1a24a538eb50ec6073c0bd93c7211617147928f22a94f44f4a53868b29461d6470d8c931db23a6438193e70ea617cc3aa86890d8a400c66892ff240a342463d849520d13a663aa8e991b5e1d9a89ed4a70eb21a2c70d875519263b643ad94a30e064f9c3a985f30ea21d5c3438d57082a4934814913d1c121ac48bd93ad285636bc3b3517ba94e1d643458e1b0eaa324c76c93e70ea21d4ca5185f30eb6493434387570e0610546ab9029227a0e943ef93ad0ece11fc3b88e090d6245ec7428cc7199640ec0618ed101ad36be3aa93e70ea21d4ca5185f31b5e50543a787df291e462c5cd920d23aa4932906d4a30e1e2eb4344868b13a64f9c46f91150eca2b2c4c487530be617e459e94a70eb227b46498e1b0eaa483476c8a130eb6465c9278a4b116e1d449e58d9b1b4644144a58d412722258c885935b27c225fc72b89df1c8a396c6998a912682278c7238e511a6a46849048ac31fba25647b48ed71a7e3f7c7218da71faa34ac54a8f6b1fde4c1c7678089011e50549a3909727063cf4a47870327ce3adc86b8e430ea250543a7875915961d943ab8495227a40a474f82cf2476453c7dd8b7d1a713a7e3ac81551c862b2c3b28e9f1ae62f5c05d91811f762df469c5415a82a1d4a8c5d4a70eb20b0c36c8755241a05543458e1b19263b643ad94a30e064f9c3a985f30ea244543b287570d0e1a2492f918b0ec63d346ab924d205244f489d8e090e561ca42a690392076030c9944f4d8eb21d4475b9003092a3d34914548fa94e523a9a3c74f0ea24f2c8ef934722de34249f78763153617546a1548fa91e1d626d7d1151596529c4f6868b13a626249f388df116e1d443448753294617cc9e58d9b1b461d6488293e12682278c7238e1b0eaa48346498ed9142639443ad924f12fe395c4ef8e451cb634d44a591971a824e444b1910b1a664684525935b24122b0c7ee8a911b4e3f546958a951ed63fbc3878bad0bf22cf438187650eae1f7c20b84151f020ff41f98daf1ef6140c8d689591ed23b5c69f8fdf1916390c7678767260e02240479347192a3d149928fb7186230dc8b791371f762df469c4c958eaa12ac64a87511f0217141f9872b18be515a645c7510b8a1dc43b384ab28123be47a48c5b1aa536be3a894a70eb21a2c70d875519263b643ad93e70ea61a247c085c507f2528c20a8417222a2b2c4f689d31312237c45b85f32796366c6d1910527c24d044f18e4714263944927897f1cae277c7228e5b1a6a252c8cb8d412722258c8858d332342292c9ad920915863f745488da71faa34ac54a8f6b1fde1c3c5d685f9167a1c0c3b287570d0e1f7c6d79051235a41b46458d85099e427c85090a322d64f149d7877119f23c248a48cbf18e645829d7ca4b249e1d649068e4302aa3b3c3b38089011e129425593af1cfe51bc6868d290cba40fc9928c9f0e723d12a37c55928dd36be34593e70ea6529c3ac8e1b0eaa48346498ed90eb61a247c094a3082a445456589ed13a6262446f88b70ea217cc9e58d9b1b4644149f0934113c6391c5098e51249e25fc72b89df1c8a396c69a894b232e35049c88963221634cc8d08a4b26b648245618fdd1522369c7ea8d2b152a3dac7f7870f175a17e459e87030eca1d5c34387df08fe141c6d78e4302aa3b3c044808f0ece492c7378f451efe25649928f6922de36c476b8d3f1fbe4d1c7dd8fb716fa))) (q (q (ReplayFast.packedGroup 6 0x4e64a1e940720be1d9a8d6ce1b09ba4b3ca6e876d1bd2427c65b8f4f253a3adc851870b1c6638849cc8c4f287a3e6c810908b235a3dec26e92cf1d6e427c65b946b280e417c3b351ada1164bb491f539986523e6c84592ed286937a638594dd0eda4b3c26e8e1b0ee21d546f482bf05824e6484f8e331c420c9c95c91aca733353ca6694bd0eca1d3c73982f505ee48ec9cc8d0b2396497c68353998e9e48ec0578299030a4e6482c4de98eaa1dc494e870b29ba1db496784dd09b2136c70d8f9b23a240848458de925b647fc13f876725661d3c76a80a724ce53343b287b117de5242933c7551c36427c75b906d1c6632dc95c926d0a0638847c0946724ce0bd479852b38ec6422c96791009bd353743b68e1b1f364b3c26e93f8a9b71d5470d84dd259e1c2c94e876725ae388409e8ee6a53b1c2c5d794dd0eda2e7496784dd1c361d6c50a929d29b6231c82e8e891d6e42647198f4f0eca2b2c6d18e211bd23934a26829705321dc46c8876716fa1d3c3aa8989212e1d143a18a4b167a497c9a992b318823e6c6858c9128f203c498a80a517b6252c9f08f0b02263ed44bf939100ca48ec72b89630ea222dc8668d2d216a30844f2897b2406095c04780890eb227ac5408fb91c8e4d8c0e781b71fc239444f0876315362acc84693d31c8a129c2528ee727e6396c4ac92eb02964d9468c52b38e16386c3ad92cf09ba4a74a6d87551d6e51343a794dd0eda422c95992b918894a763ad870b29ba1db496784dd1c3632dc659929d0eaa46943a792b9256631160538c44a53b1d6c3aa94dd1c364b3c26e8cb7213e353c6598d1f194a32a438592d925c246943b88765187339cc80792cb05fe1d3c7cd8c4120c630e43d887671a161d0c07880a5022601948668ffb04ae06ec82d8bfb24d9536e3ad870b259e137470d94db0eaa4ae438594dd0eda4b3c26e8e1b253a422c9fc81fd25661d44807876304f64f52959d08b281a07dc96b81fd1baa38843b180f305fe44047d692bd0e9d4a763b894dd259e137426c8e1b1f3637ac96b91f90ece1d143ee8f97204a3dec94e8c5ea9b71d6c96c8754a9bb1d54345876f29ba1a4436992cf09ba1d9c3a0877125ae536c7bd8ee6a9b71dbc8fc8e1b09ba4b3c96c875b09b2414471c94db256553763ae874d0ecd536e3b686931f021ac4851847f090a1a4496784dd0c864364a6d86d125da50d2a6dc76d0d263e047599054a9b30554a4253eba97a1d3a8bdc50d20893a1e70d84d919b750c47fe941e9be3130495b4d83a142428c8744c478ea21d5c6d687591ef605343b886ad188e360c25c8d3a988f1d643b886ad0e821a4c34887511b5a386c3b784a509563a1478b8dcd188e50f477e8df31be2336c30986111ea239b42688c5d1d0d4cee3a78def19e63c6a663ccc7267534566638d1522f545268a4917aa7cf4f9c9f5548da91a45ea727ce4f22f552069f39480a6974d2c8bd4f21998e3c8268cccc71a314906920917aa5c34f9c9705167a7ce459a858d3e721615086a10917aa70b331c9c24fc5998e3f12a0ad3e7282938de71b917aa8ab51548bd544da89a45ea5f4cbe922f55096a12917a9f473e8c8bd5427a84e45eaa38d47122f54006800917a9b0f4f9c6c3544fa7ce513aa30d46122f54ede9db917aa8db51b48bd53a3998e4e8a98dd31b22f5535e9f392e0a8cb51948bd4eab9d5645ea8b1d3e722c645ea97ed2fd22f537fe9f38dfea49b49348bd5437a86e45ea69ecd3d22f550669f39418a63b4c748bd541ba7ce506a96cd2d922f550b68bd8cc72859505ea0b917a9b1f331c6c7917aa5374a6c8bd5405a7ce5012640cc8122f54fde9fb917aa29b4f9c8a64e53a7ce394a94cd29922f55046a08917aa51b4a348bd5413a82645eaa19d3e72865502e9f3940aa80f501c8bd5179a2f6331c8bc512da25a45ea9b0ccc726c14ffe66393fe9edb331c7b65349998e4d229c8ccc7272136866638da09b47331c6d14db3998e36ca7e1ccc71f854e1e6639386a65f4cbc8bd5263a4c645ea6a6cd4d22f5397672e917aa3ef47dc8bd4e8fa7ce3a3a98bd31722f54cc69f39330a38347048bd52efa7ce4bba97fd3e725fd4846908917aa03f407c8bd52f9a7ce4be2948d3e725214bae975917aa56f4adc8bd52afa7ce4aba945d28b22f53e3e7c7917aa3bb47748bd51ffa3fe45ea932d26522f538b6716917a9cdb39b48bd520fa7ce483a91ad23522f55356931917aa45b48b48bd5125a24a45ea8e2d1c522f539569f38e54a26b4f9c89a51f3a7ce47ca8a5d14b22f540569f39014a32f465c8bd518fa31e45ea8c9d19322f5449e893917a9e3b3c748bd5131a7ce44c2809d3e72025445e9f39116a247448c8bd5113a22645ea8c2ccc723093f2e6638fca9ee7331c7b94fbf998e3efa7deccc71f793f8e6638fe29cb3331c72c4f99a7ce3e626b8cd7122f53cee79d917a9efb3df48bd4f819f0245ea765cecb22f53b06760917a9d274f9c7494e89a7ce3a2273fce7f22f53a1e9f38e869cf739ec8bd4cbda7ce32f2a69c38122f553461be917aa99f17ec8bd505da7ce417270ace1522f541169f39044a99b0e348bd54cb8bfa45eaa64c5f522f5531e2f7917aa98b17dc8bd54c38be645eaa60c5ff22f552fe2fc917aa97b0e148bd54bb886645eaa5cc43122f552de20d917aa96b0ecc8bd54b3877e) (ReplayFast.packedGroup 6 0x49c483086610cd243cc33c94611e1e340c6378c49180a33a48178d812736494c16b848f1d164274248836d007642a48078d7f19823e1a696c76f208638748ae875b0ea2433495c8f970eb23e8c80e8e05204a532ca618c531ef64fcc6ab8def25e61d3c0538d7b1ffa4652a2bd21328ad433670e875ca60b4fac75b4e5f9bca11243308e5ea4eb49d469c51238ea240341b2855d22464c129abce451fb227ac4ee910526ad4f2e9e587509ddb07f48c950d5a132368c6d4934113c6391c72893d31b4e387c7f0897f1cae277c7228e5b26ca2a547b59209167a1d8c54d921f26da2a2c6898aa316e639bc55f82a31a4a467c6859145262a46126a5d137270e344a8d7d42b0eba455c80d5253a4a646ba884d0cb221239ea613c76305064442803c64d0ec63c343b2911102f600f40fa8e25017e401c91d8c271a96022486a50b98ec600f40bd80a7039e48f43ae80e301ca1d648888e2f019a3af46b98e65020203a45ec90b920361d6c0448773180a095c62a8e3304323bb28a6d4cd22993c2e72d8fd3142a3fb46a489daa967533ca594eb992862504a3c8eb8a4cf2e7493393baa9233dec78452678eda07f483150598ede530482c8e5ca1fb386c87e52b39c0a39c287ec76f21fa41663f1902aa397386c1578d709c231d5c6d68e10a35b12dc8d6947ca7331d44a5a8efd249a171473654dda0561f7c77a51fba7be1f7c6a6529da986428c82253dfa9864f7aa6dd2f3296a43a25f4ce171d4a5154a2f8be8a8f751ec3ab4e7d9cfa1d72708c757096e384283bd117282a532c7c04f9fa6e63452971c943018e25028b3ca8303262a02930cdbd215a4982629cdad27e550a65988229165d437e72190df0ee13cbe91d8f2ea47b48f43ac4e3d842a38f49574d499b5636d2a59d4b31a914f5e93f93d69c3b51743aa50959536366c6d193e12682278c6d38fb91fc2391c72893d3211e252c3b1912d1a824e444b189811cae277c7228e5b26ca4d4c84a52738eda190c93951ff9a824e42930cfc924c1508e3ab8451231a402261bcfbd13121d546d5936313b63fb47f3935b15224dc47ef8d3f1dae3da47df94771f614d5e9c893569e830bd476d5261a4c23fc26adc1851ab55206a5e9130a8a3114c958504da8623b8408c904c992f35049c88f691dae34fc7f78fdf24fe4dc455f8dbb2282495c8c253d7957248747e48b411fe2344c84b8d912706390c9eb4ca39c2a411267ac5011d6d3c66a2e8754a61f1dc4116930e9f1315242a98e7e9d6335543b84ddf9bbe3ac43b753b992c24ee46634f5f8ea236b46ac9316985b36b43ad8759096e30b26f4c751235b1d548d68de91ef648a495c90249bd31d548d68de91dce1d9a7bbc76f1c364b24a1e8765299a427a6f4d2cf1bd21d548d68f770eda1a2c3b7869309ba136470d8f5f1f123e843ad8e4b287a41727c4c76d235a3e243ad814d1f2a3c6439387709f131db48d68e4b1d6e125428c4e4ba14642847c08e4b0d561dc27afd2cf1bd21d548d68f770eda1a2c349869109ba136470d8f5f0eb630b40aa87711f1238e48da8f091f0233d48ea4f898ede377c7c4909f299a39cc3b24f89a87a1dba90cc75b1c7238347c054458eb6428ca224c2d8eb61d647a88efd07a64c5c66b91f29ebf4b3c6f48755235a3ddc3b6869309ba13640a681490ee21d647a88c6707923bf41e98dcd241e5344a698f490ecd3dde6f48755235a3ddc7bd87511ebe53343b28c2d1bd6136470d849524324b2473990511f063e240a48ca3192e1d649758f50a43337a43aa91ad1eee3dec3a88c2d1bd6137426c869b2432530ca369451290148667bd8deb24321dc493781490eb23d441e291949eef1d547bb92b920493d7e3aa945d257240943a8875509b64b3c26e909f09b237a461692bb0ede517495c906d0e061a6475b8cd9196e37ac8d68f7b236248647af90031e823e5ca0252bba13e32dc7198eb71bd646b43878e7923f24ae4a2e90251ef63e0c193940725763e5c3ad4c2da59e37a43aa91ad09ba386c616909f1c6630dc3b78e791bbe4ae4a2e90250ea246c4a119002a363383497f4c37a59e1374616909f1d6e33643878c36985b1d54a5e874f259e13746f491ad185a4a5c9fc80a72116386c345900f23a21d8c8d891ff0ece07dc70e869b299a1d9492f84d9257249b4a14829718a630dca618d4d2532459a61bd2b90ea24b3c3aa91ad09ba4a5c845876720063ddc34d92ed0eb23e5c61b8ee6a8531d3c053900f0ea245fc9a38bfb0eb2398ca1492ec985b1d54a5e874f299a1d948d684dd09b2386c3b792cb05320a5c3b38c2d03ee3e6c36386d925723b9c92e84a71ef6520c9718ffb014e035a616c76f0eaa53343b28e1b259e46b496592c909ba4b5c73c8297053252f43a7925f1a9e136461687631f3e1dbc3b392d7297a1d3c24a8ee71ef63b5482880a7281a2fbc6834c2d8eca497c0fe81cf02f60bcc616827920ed508e84594229c1f32147074c2d8eca084c61651ada8ba1d7296dd43d0edd4aee95d8f509bd337a496d875c9bd31d9c6f4876f0e7a1dc496784dd0e12427c26c87010eaa3b9c7bd814d092a41426f4c7551bd246b4a6687650e164b24a6d929d09b247ec24a9050a3f747ec70c51ad9bd24a748d691fb1c3146b68d68deb1c36137496794dd1bd2427c65b929d1d6e428c3858e331c42)) (q (ReplayFast.packedGroup 6 0x4b9a82cc7550ee251447ca87671ebe38143a88dad1c3a37a43b28e8f299a4164895909f25ae50f47148e21189e4ae47738f971ef61d6c97c93251ff64d1c97294029ebf387495c901ca8a33e546f482af0ede433439e8766a73f45849d54f958ea23e543b353db9ef636b47d081491be64f6a7cacdad1f2a4e7c3b793010eda1d5470e8de90e821dc4a1a91f128a2422c2e68f5f25664b627afcdad0ede4c043ad91ad1f023d7c7198de720893d7e7108f271bbe38147af54519f2a1db43a08771273e1dbc98094351b5a1d5470e8de91b8e1acc89992b924ba39f4702875b25ae46b425b94511c4144ce96384f120053e5695c8f949ebf470c75b4f958ea236b49cf876f26021d5470e8de9204a40747bd8e0525ae38a47108ddf189e3e549608f5f0eb205548998c8129ae1d9414c87671dba436c3b191d727824ab40538ebd0e9e443c88b9415289a32e27afc75b0eda37a48d68f5f255a329c2e68be89f2b4e7c3b793010eaa1d446d68e1d203a381496b8e211bbe40947bd876d1bd23e5c7d08f951d5a385c8d98f0d211637cc8898cd3213d4e7e3a8939f1c0a387495c901ca73f1db43aa939f09a63f2c7bd8df725a23794a4587470ecd522e3ad8dad0eda37a48668cf7260217342e2948a9f97387495c9024a6ef092c9418d8d26ed4e7e6d6876d1bd21d9c3a3939f1ef637dc3ad91ad0eb23fd40aa871b2266532ca02539f8eaa3b9c3b3548ba80a50f48f94c79a8be38029a1c5cd1f01330e4bf8e569e4f1d1c79354879bd61b2c7cd543b8ee21d9c3a0873d0e862e745d78b3d287530ae3b88c55060a08b46158146a5831d9c25387549cbb336475b5261a15e4982651cf811945378e3b384a70ea95196a3e8750a63737a427452218eb612dc8fb8f8f24414cde95c945d02d52fc65f88be71cc5309e3b181fd184d2fb65f68c5798ae04ba96ed17f25ba4cdc6ea515da27e030c3ac50cda19a1d52969cce320b9423e6ab8dad1af53dae7b5908f25a62a4a8abcf811d6d410e6728d94a19b4334821875922ae4ae49149024a08743343b790431a5a1d5c95c915d0eda38740b58e050ea23e8c6d694752009457686692b928b21d9a696d0cd257234b43b694590ecd414e2ea90529a5b387495c8d2d0ee21d448ae94670eb145768ae89591a5a3d145d690cd0ede4c6c95c876728b22e7484b8e1d0ee239f43ad9043299651945258a131312493c5ed8fb5232e42646d1928712fe395c4f28fb91fc2390ca6193cb1bc6377c59e8e5d15961d9445b8d411b423c844bd936313c24d5c7eb8fd11cb64f4c9b291a1152a3dac96094871c0a330c3a78c070ec62a6c62989d313b64d0c4f591051d2a4d8463c8fe71a36495c9ad8d091ee6482490f8fdf15864db493f948aa6871d943a7925f0eb6493c5ed91972132368c943897f1cae27949e588b71a823684790897b26c627847eb93571fa24f4c5098fb51f723f8472d9365152a3dac8d08e43167a2b2c885935b24122b0c7ee936b2686422c0fb8dd5201e46448a7924d157a487c7ed8a8b1b2e2a8c5a08ab9273d4d0e3a7876515962f6c84c8da3250e25fc72b89e51a823684790897b26c627847eb93571fa24f4c72d9365234248245618fdd1522497c7da8fb91fc22a547b58e43167a4d0c5be937b2286451498a8c971f9646148a9d27f22a5330e70e8e7d0eb638148b1876f297a37bca0a9077201e1434a0885090a0a422c66193f520da1d8c9a18ee308ae4b348eb54879c3a4ae480e548b9fba2afca45536b9c864f2c59e8d1b24ae34247de921f1ed22a2c9b68ed7154634fc55f936b233d4b0670e8a4b219a1dbc98d92b91a5a1dc473e8a130eb6493c8ae8989232e42646d1928712fe395c82194c329964f2c45b8d411b423c844bd936313c225649ab8e5b26ca2f6c4f28fd71fa24f4c7a28bad0ece51645ce909728ca378c3798ddf1c662cf472e87651ff64b043a78c07014e517c06b94870ec6033c16e82e116fa09fc7769027235e3dec0ad815913d63ea47748c7925024e5c5f89029235a33fc6f24fa996fa2f6c84c8da3250e25fc72b89e51a823684790897b26c627847eb93571fa24f4c7da8fb91fc2396c9b28a951ed61dc47218b3d15961d9412990331d42074483f82a11f52451405b93849ddb284c3ad924f17b63ed48cb90991b464a1c4bf8e5713ca3ee47f08a951ed61dc47218e05047a314c74a903313a627ac8858ee126b64dec87354878e9e1dc49a18765184e1f1ca6594c31c66521c684924d25da346c7028c7904a94b063b7836b25821d8c8b18e051dd9521e7fd8a4b1cfa284c3ad924f232e42646d1928712fe395ca6194cb279622dc6a08da11e4225ec9b189e112b24d5c72d936517b627947eb8fd127a6390c7198b3d0eca497c6038c27014e2a6c9ea836b01ae2df4a438e05204e463c12a90c12166056c0ac8c0303a23ba48fe928100922f549915487a43e170c0538a130eb6493c5ed8fb5232e42646d1928712fe395c4f28fb91fc22a547b5897b26c61d94629948713a64a045fd913722fe344c9bd8cc726b644144f5910aa2bb129c3b34d2d8ece410c719931b1cba1d946968763039e43343b781fd04ae4ae48ae8de30ea21baca659459094e1d8c0fe81cf1c3a1d6c80e8e05204a3dec7cb87591cfa301c920828324364d549a1874f1cd60ad460e8def282a) (ReplayFast.packedGroup 6 0x442c9b089ed24d22562985d30b1a222fdc3a7530b8eae38743ae8f310ee21bec851913b25723862688cd570eae029c6bd52519c3a4ae47cb53a18a424e827a0c2971e812fde3aa90a3282a1d42982cd570f164c12798ce1d0eba055495c923e987352f495e4db78ede1d1c8664c6d8ede1cec8664c019c3a052481252bda146411296dd22925b61d6c95c8f96a5b71d5470a87509a0b329c6558e051a093aa66f7874e98e31a2c86653db9c363d9a70ad0a31c293b166538cab23e534163a88dad23e53cbe7978756a55753743b7514d92c644149c84e15a99a32ac6578e15194e4534a5590449b170abc3b65263a4c61dba98dc4b7247e3dec8b8931b02aa05243b890711c721bbc70e901d1c0a362c6d687509b171dbc75b905d1eee125ca1e9301201545c62429170a63712dc91f8f7b2636379467f87511b5a362ca568eb72556125c28c54ad9c0a52b480e52ab878a36b4970905d0eca3e8c964905923ed4c6e98d8dad0ea14c6e25b931b255545c67bd851920e21be48b84e4b8eb23dec3ab91f71c96386c34992c907a639cc09e9316994753343ac875723ee1a4c72583d3078a328a725c7570eb247dc34984b719263dec67f8f511bca3e847258d04a9af356497c523f9c3a409267accf51e8d5166a2c8766a8fb1db415790209cd3274c6f489d0a873468470e8a4b13121d547f2935b1522482482193711f623452a37d1c3208934b636c86db1a5938d63ad876f090a1bcc8f24d478ede5334a609016a3bb1db48e88db9206d429e67890a71abd451e37a8e531f2312548f24e498eb21d6c9108e48987f1dbc39e8ef4a4c71cfc93154759b5a38146b190590eaa4b043ac92b928ea52f492084990e9e4fcc61f8f911e8e31ec34d8f4b097e451c68491dd279e3fec668932b1a521d9c68684a51a8e19148848e35018651baa3ad0590eaa4b043ac8dad2836427c75b92c51efe4a347c0947528723d1aa3acc7308f23fec95c8dad255a51d49a3876728be49b41e88cd11a5212940618de528de1dd2960d2b91b5a324c823849928ea0f4c97f50598eaa38747ca905925820abc3b787511b5a4ae480e8e7d28ce38143ad8759235a1264a3a8fa3213d4b063a88e1d2582381495c901ca5831d9c6d690590eaa37a49608e3325ae427c815876f1bd23b9c24c8e6928f94b063aa8f9520b24b041618759247e1d6c8d684510e9e3b9c24c832729ae388291fd0590eaa053477352c18eaa4164960814d1dcd4b063aa90591c3a1d6c960874f08a246b46a1d2b91a854b063aa8f9527ca1d6c6d69059014e4b043b294cd1d1e3a2484f92f90ede39e486e90a3299e348417a92ed24761d64089815501da48fc76252c19f2a4f946d690030eaa3e549608c2727ca4164a1a84a50eaa36b43ad84ab235a0f241e993db18e23aa432290d125721264603909f1d6e483c65a94169d531d546d6875b235a114c1e984b71c123aa482e91e51f464b6a754c75508a63e0424c875528363b9c3b78e731ef64ac29edc3cf25d639fc75b54d78ea236b43aa8e8f0eca427c7d18c53184d416682c87711f2a1d546f487671ebe4c04a6b908b03fa07dc3b187511b5a4f6c702824318a64d2c1e9874f014e3aa426993ed1c42377c77384931ef64af482853ed8932361a754cf9529ae41640fe876321161d449ed8e0526961d3c0538c5307920f4c6d6948306ca1d543b384ab03ee37a43b88f5f260246b4a3e875b1e96044c91d8d23281a4bb439e8d871f4653447fb8f490ac2157c83f53db8eaa49743b34cd989721124a3e52bda92e503495e54d78eaa1d9c92e90590ea23e5475587550ece37a43b88f5f26023814a6b8c5320061d8c920921b213e3adc6ac85cd19b23e043ad93db1dcd535e3aa90590ea20f147ca8eab1c0a0f4ca6b87651d523fec6f487710ece3d7c98093ed257230043b192410506361c17992cb052e37d2600cf950eaa1d9c7738f7b0956129495c90590ea20f147558e0507a6535c56587651d520f841e783c91ff637a43b88f5f25ae023c0448989116e3ca46cd8da3250e4d047da930127da256470e8a4b06d64f543a78f0d04fe029c92f926d023e3ccc60089eb18da36847909349130236dc9b189e513c2391c7228fd51fa23f849e98f6b1872427c75b920f1b0e53249658297228a45fc798939117ee2fd405b897102263da40328ed7228227747f68fd326ca49446b387751cfe34443ad93230ee6503412b822b1a0d4946a43943b1dc64d6c9288fe698731d9c2528751078a0f4ca6b87651bd23d7c9808d4f09324bac8d68d670eb61cf43a08c389d531d546f487710ece3d7c7ca8eab1c0a41643a8930129063aa466294cd24821d9498585d51e563c34252849928ca4bac6b3860d0e7a48146ef8e72a7db1d5425387669ebf1dbc39e90cca8a3377c3778e20a0b31d6482c87550ee251447ca87671ebe38143a88dad1c3a37a495c84a71dce3e5c7bd875b27da4b5c973849524824e7c14b90f1280a417490a9482a80b50f48b09066a73f1d6c71491eb0e7a4e7c83352e78eaa1dc47af8e050ea236b43b394511bd2387495c8f970eb64fb496b8ee71ef612ac2529059213e3adca1e92c51efe4b9c14b8e290e7a51cca0d921b280a1d8c895d32506ca3d24a2d8ef0a5cf3e5495c87511b5a3d7c70287551d6e1d9c84f84a7251a43c67fd934721e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419c0bd803d1ef62f945f58ea698e331c43b74f67a9421d8ca6392db0eca073c89d876d03fa3c1c127876f1c661bd48158e1b191e1d9c9858770a943531c89d92db0eca528454d8d4d0ea23d9c3b68f0725ba1bd43b752dda9422a6c6a694c725b61d94783876f29861d448158f671c364a526a6ce1d0eb95286a508d4d02aa52127a1c1550eda4b6c3b28d23191e3d0c78f92dc9a9b1d9c3b887511a9a1d145258f31298e41644e8913b249e43e484c8da3220a4f849f189e31b4e3d9c8cc8a131f723f8437d90a31aee27b47238e5127a63dac4c4897f1cae277c7228e5b26ca4b6c4a58b9d167a2b2c85187710df634ac6bb89ed0e7a2ebc3a28a4b09564cf4989935b221625842538958a62736b46578ca721be4824a1d936d156a2acc66a931329723b12695c47d0a46419a6a6cf670eda2e747988dad2452353489d94c71e62378c525905913a2493c87c90991b4625646d493e313c626244bf8e5713be3f5c69181fb239e22dc6a09105129645344bd93911b6a4d5c7e893d313b63da476b8feb1fa64d948d08da71faa34ac7b587710df62cf48518caf194e437c8cc8a131aee3f9c4f6935b1a7e2a447ef93710ee21bec851933d175e4ae494e91f52881353689d8d4d195e329c3b894c71ece1db496d87651c0e433c9148a4b22761bec5ce8f3120b227446d38dad167a493c85190f92132368c6558219049e1d9c75081d1220a4f844a5898927c625fc4f18e5713be3f5c7ea8fe11b96198432d91991bca284c6bb8e5113da4f4c7228f6b1cb64d9466f8daf12b24ae4a4a896123ea05440a9910b20ce4d6c24a8f1b28de4a74a21546fa5b632bc65390df27524f4401b932a99bf198474284bf256d372e83f8ef91bd6372a7b3cf3120b236b489d9245265a3d9c0aa94849ecf44ec85187710df652540a48f7b20ce121486c8766a98f44ec8518f31298e3d9c3a84c9396ea44a261cd1fb0edd46368c68c38a1fb44ec7988ca7195632bc3a88dad21fa52c4a1950fd9e621d4487e90592276324c227947b286a1dc43a08766992743f470e8a4b1e6241644e8913b249e1d444c48bdb13c6369c87c90991b4644149f0897f1cae277c7eb8fd51fc2252c59e8dad265a491496d8765159625644b0897b26c6276c7ec93611fa63f449b293d31ed61d9c5be87470e8239bc3b88f45192647dca1a4c939b5a428c6578ca721be386c369929f286a39d46898c9314263f9c9ad8fc7156a335466f946ea1fb38743ae5269a4d21dc2715d3111aa1397672e909ea4931d940e7817b1ade4924715905a988738bc8ac8c429ecf36b4a58905ca2771d6c95c913b02923874812530b8ede1cf477a513b9c3a1d7292fc75125d6314a9b7c73d0e354fee90893faa17f03ec07c8d071baa45fc85f4f318eae1d5470e875d1e624dbc3b794c324be44ec076930b0eb605247b38e1b056643f479b8ddf20553cde3b882c30eb63cdc5f692849ecf44549f58f66a6171d5c92f913b01da1d549b7876f2986428c37a902b1c364c2a5fbcbad0ee242dc9318cbea4bf1d5c3aa8e1d1e624dbc3b794c3056a497c3a794bd1ece1d6c95e8def0ea13d9e8cc8f671c0a355c84f525f9e621d5c96d925f0ec944ee3ab8e1d0eba3cc49b7876f2986348c683913b0e9e2fdc0aa81490ee21d6c87e9251216944ee3aa8e1d0eba4dbc3b794c3297a44ec3ad90691c0a3a4c84f8ce31aae4f6c8154bf79e620b2c9b7876f29861d5c70e875d17ee1d6c07491151c360acc87e902b1bbe3cdc74d8e95250a307c62b513ba1464dbc3b794c3257a405ca55875097ef4dbc3b794c30dea40ac70d91fb21694dbe79887571c3a1d743aa82af26de1d6c851876717ee1bec982913b1ef63b9a5fbd36f0eb63cc43ab82af1c3a348c3b8919d1c0a2fdc3a792e72476374c796875726de1d6c7988e1d0ee246747028bf70e9e4b6c92f8764a5cf1d5c70e875d0ee2055479882c30ece4dbc3ad90a3055e4b6c3b292e7298651949058299260a07dc11680eb05e63bbc6ce52e7a6de1d6c7988e1d0ee2467470287511956329c7db91f2a8cb38cca6191daa6df387495c8f969e633874798875b25723e5a688c29705fe3b6a787cc491e1d4e863b794c30e761bb477a52698d52198477c4f318eda3cc48fd876ea4a347ec3b7530b8eae374c7708d570f164fac8224f31a5b61d943b68f310ee24c2c92887571c3a1d7459e86fb13a626243aa924f17b6278c8518b9b1496369c56590f92132368c6578ca721be1d4445b92692986334c66a8baf25962ad414b82990ece4cf475c93e1129625fc72b89df1fae3f547f093a113da39147e893d31ed64c14074913b14264b1c72d8bf726ca1d3c7e38d1126dd4c163aa87571ba63b849828e0524b94e869d087709a231d5c87c8d23229a35048c3806b240549a637d90a3194e32ac934921323e549a63ab8e1d0eba1d5470292c7295641a4a22913b208a50c46e994bd0f161d3a928cca7195632bc3a894b1242650ca985ce1d2616381495c901ca6171d5c3aa930b1956329c8f98cd5156a530c5d78caf28662cf470e8a4b13a626249278bdb13c6369c9288a131f723f8469182bb239e386c798877117361db496d8acb21f242646d190df220a4f844a5897f1cae22dc4ef8d411fae4534728897b27a64d8c7b589db1fb2396c9b28767267a1d047e3935b1fce) (ReplayFast.packedGroup 6 0x3af46b98e8302a22f643b980490026416a6b0c219052e35843aa8e8f1db54aa608080eb25523af27c5c74f014e36dc7c58c250ec600f45f8817b217130962ea8750a17336dc3a780a720b231d415d8f8b0432422c0e7803d049e398c3a88e0524863acc5ff8755222238bc75e90b918360a5c3ad8d071c9e309285cc74f014e41646db8763039e086412b8c27193205ec85c87711dd23e2c71f9320a1731d3c0538e1d0e823e7475687591bd63e8476c90b91f2d32667869110a26337bca5e8e05222e39746ac8cb7226131be70e92b9203932167058c8518de32628aed15d1dc546ae0b58e052426427a751cdad252137866f087569ecb1d448fb9434a9371714a4d54b39c9e1d92667cccf1c9d31e663c900e9cbf403c63c8770a1f352fc9d5513b8ede1bbc99750bda17a4182727ce15249a4be2706c7511d9a3834786945f01aa403408a908ea0ef1d446f78d5920ed46f68de92d11c9d46e68f8924c9cab52f472a4e3d841e38f28f7c759195a329465585c521d23ff474391e723dd4fd61578e1b1c2d483ea64920ea5f3533497c5039a236342c17a8f24a6034f7498082f7255240e41924f31a57212646008eb721421d6aa63c1550eaa114c2248d770ea236b4a638e051e620b0c9fa91b90eb644ec801876721f20a0c13f87631cbe5334a5994d7279e3d9487682f51d45397e87c8f0d0eaa11443a794c71c0a44ec9fd876504324ae472f50f9a55a531c70293f50ea236b4993900ea277531c70287511b5a1d5496b8b9d1c3a292c8dc8a1322762564882933f13124d043aa875b249e25fc72b89e5232e42646d1894b12c225ec9b189e11fae39449e993f5298e38143a88dad116e114c2248d7721f21d8c54d91ab299a4bbc74792f91c86416459e8baf194a4d7c90f89d1198e4bb46a08a9313da4e449ab8aab22163da47858d3326b63b5c9048a8b1a7e2b0c5518fdf157e3fa46df90af233e42b46de90971f923dd47a28b41167e3a0492c8d36a35746aca638e050ea236b49fa8ed4a35746ac78692b91cbf44ec9568f310ece1d94a6381550eaa11443a7845301ae4cac69482f5052e397c83f8ea11dd606c40d3808f01123afa8d5d13b255a4ae406750f99e620b0c9aa51b9a5723002980ce8f0ec94fd679882c3298e1d443aa93f527ca4c048dc92b9180146e63a882c327ca386c8458e051b5a35dc3ad949b23721d8c90a84991d6d526e6d685cd29353cc6a638e050ea236b489d875508a21d3c9568d770eda4fec798908b27ea17542e885cd0ec6342482c808f01124b5c88190f90eb646ac7c08e1b0d163a2475b87651a9e05ec78f905b2492038c83750f98ba217543b1908b1b5a4b5c88190590e9e4fec70e948925b6524c7cc8d4f299a492296dce1b0d164b62798d4c71c0a1d5495c91078ece1d446d6876d255a441c7529055093251aaa63ce1d233544ee22787549aef35dc3aa50fd8eaa35de6bb8e1d0eb935de3b38d7721fa1db45ce913b298e38149278f3125b62b2c87c90991b46348c6538cab195e1d446d694331ac647cc9578b3d1c3a530c66a905914962ebc55a88b713a2369c7a18e1b23960ab48fb8959239e27b48828da91a823d744a5939113124f8c4bf914d21ae36ac7b48db513c6395c76b89e113b6391c7f58d3f26ae3f547e98fe51fa23f849b2935b27a646849048a911ed63fbc5608abd1fba3f6c9118a131fbe2df49eb52238eda0ab415582c302aa4b6c3b28d231c4e0a5c91190bf18453d76a638e0522763cc43a88dad1ac643f43b68f431956329c82c8e1b23ee47cca618baf255e35dc1618155173a348c7a290971eba4c3c62692229e87531c6558e052276329c79887511b5a47cca6190fd0eda35dc161815525b61d9469191d11e3e3e6c81087631baa09fc7a18edd22fe314c1ea80ff025d3d765098f311956531c702913b194e32bc6d6943320b227446d388b723e6335455a8d631c3a292c59e90fd0eda35dc161924f25b62b2c87c90991b46437c6918e1b23960ab48fb8959239e27b488293551b52350470f894b2722262454d93e312fe45347f08dab1ed236d488589e31cae3b5c4f089db26b6391c7f58d3f26ae39447e98fdf27a64d9493f8f6b1eba46849048a91157e2b046df91de9aef1d4495c913b0ee21bec87e876d173a531c70290a31e62329c6558dad23e6397460094c31aee34ac5d789ed267a4904a638e0522763cc46d68d631c3a292c5098cab194e32bca19905913a2369c70f8fe1116e47cc66a8ab51cba534ca688b3d21fa1db492792db159643e484c8da321be44149f0894b13124f8c4bf89e31cae391c4ef8e511c8a4f4c72d8f6b26ca42448d08fc715824d6c7ee910b269e25848a68b4112b235046cb91cb113e22847ed9295079a2af454d9238a1fb4ae4600923f1e6243f4a63913b194e05547bd87710df6341482c901f19a64cb467c54c7a98e44ec79892db0eca52843b181cf1a9a3d9c87e8c710432093c0fc8d23182a341c78390590ea236b49149245265a37e48cc92831f1a377c66b86ff1cc2463495e8d0d052e1d3c6a78d2702f600f47154f8da5b61d94798913b29421d8c6a694c720b23d9c87e8c71039e08643a89229233236b4996924504a6428c6578ca7292a05547bd8f8d0ee14a0e6d6932d248a428c802949323ee4a0c67b9423255a3434704874f0dfe)) (q (ReplayFast.packedGroup 6 0x38743ae875121164164823947b0d26521496d8ec4a90b38743a8875d20b2384470294849d8b1d446d692ed1cba428c7628cd723853e1695a87631a52500c7be4d958ec62a6c6ca5221a4421d5c3b68f851c3a1d743a88f651b5a1a2c95c923f02aa328aa42c7571b5a5214a6c8ca39946392c3b252218ece488492e527797b642646d18da912fe395c4f289df1fae39449e98e451cb64d948d08a8f154e2b0c55f8dbf1f6a3ee47f08f6b1fde49dc9128d131fd22dd45b98fdf054a34fc9b98ed71f7a3da2910c76d1f0a38143a892211ab61d648be8e1b0e1e1a249098d5923e548861258b3d116e1d443b687671f0a38743ae808f04863814525924f13122f6c7da922112b2465c84c8da31b5225fc72b89e519fe284c7dc8fe120b2274c4ef8fd71ca24f4c7b594891ede2e6c5be8e4321162ebc64492131c42437471482f527ea45e43ac89eb1e523564898900f1c8a400c6a08e4f0e9e3fec72d83d525fe368479087651596029c8c38f0117de4d944bd910b05323b8460881f5182e4d8c9ad91450ec62a6c6b28f45212e450c9c28bff17f2343a8bcc7671c3a1d740aa8ee6a7eb1d9c70e875d22fa1d640aa8ee6a2fb1d44702876722fa3e12644c7511c0a1d9c7c28e1b19121d648bed1f11c9e45f2644c7671f0a38743ae8e1b19120ae45d7824b167a22dc3a88e0519fe284c82c89d32442292c8cb90991b462624927895916fa390c845910501d6252c89b896112f64d8c4ed93611fce4d6c9fa8e4f22fa50d29fad0991b4636a44bf8e5713a6277c882894b12c225ec9b189db1fb2396c9b28a9117b627947eb8e5127a6468470d8fb51f723f847b58b9b0eda4d7c8f88d4113da4e447b48ed71a7e3f7c9b88d13212e3d143a086ab27e9356e3b38e1d0eba05547734e65a1da39940668d5aa2fb092c59e876d0ece3e1470e875d011e09241218e05191222dc3a88a4b19fe284c927898917b648844ac91972132368c6d4897f1cae279482c89d313be3f5c72893d329123dbc721908b23e23ca46e38d410d5a1acc6d08f2112f64d8c9ab8e5b26ca45f48bc8d4f297a1d3c73187471d4a3a44786876303f200f497b937702d2033a731d4bd1a9e1db43568f450ea23ca45658765116e2e6c5be8baf1e82425c9758e6d20063fec6ab924d1cc64e2487e8bff228a27ac6a552eba97a1d447948acb0eca22dc5be876709ea13cc4f58943270e344c5ba8b730cda19bc97551798ece1db49108f850ea2322470291f12116371c359917d0d5a37ac3b28e1d0eba023c121823d04963ff482c89d31ede33fc4ac8e4322f249946f790772696115c80791331e821d8c9588ffb223649b48739032a4cb1db470e8a4b1426493c4c48bdb232e42646d18da912fe395c4f289df1fae39449e988b70ea23ca46a08da11e4225ec9b193571cb64d948d086ad1e8a2b2c3b28b3d1f6a3ee47f08f6b0eba52245cd8b7d24ca3e04a2a8eb7202e43f4729921319aa27ac5d78f4105722ad48859097228a4e14560935b270e2f847ee8a911f3e477a8bcc76d0ece3e1470e8a4b19fe284c92788b7232e1d447948d41131248844ac90991b4636a44bf8e570eba41644e989df1b423c844bd936326ae396c9b2908b1b8e1ab47a291f104962cf40478e0519123ff4a448f6f17362df4721917924ca3e04a2a901719ae38e47bd8ee6a4cb284c9278bdb232e42646d18da912fe395c4f289df1fae39449e988b70ea23ca45658765167a2df43b394b5283649948018eb7175e13d4279909713d6250c9c38d1316ea2dcc336866f095639fa8bcce1d1496284c92788b70ea23ca44c489590d5a3d143b28def222e505483b934b20063e045d7876309ea13cc68f8cb5212e446c4f5894322f2344c9d98e03205d45f695680a70e9e52f4a0a92b51f0219248be4c89916e1d443b687671f0a38743ae905913a633fc5098a4b1312493c910895917362df4721908b1912029c05480a10e9e44dca5e8def18de381412582431cba2cf4a6b87651a863ca483b934b25da371c8018baf1e82347c35684f5228a3d144f591792251350e3ac81551dcd535e70e94d71a8532263a88767211632243ac89eb23e2371c92e92210ea2423c3b687671f0a38743ae90591dc237845258cff1426493c4c48bdb12b2465c84c8da31b5225fc72b89e513a6277c7eb8e5127a6391472d9365234222dc7948d411b423c84885935b24122b0c54886ad1e8a0ae47da8fb91fc23dac7b78b9b1c86422c702824b011e520c0b492f920062cf47fd80d71e9a1d9456584f31e661d1c7ee89431f8e2ebc9c89395212d37863b38e1d1dce1d72644c7671c3a1d740aa8ee699ff1d9c70e875d029a3b9a96dc7571eca36b496d4f858eb648a495c949ea443129c3b34ecf8eae36b43ad875d204e3b3c7bd87592442411c7c284b719fe4b4464451e9842247a2755c7571d5637843ac8d770ea2526c3ab522fa45e397c773522fa4ba43163ab87511b5a47dc802932d29061d649568f650ee243149178d2925724d1a72fc75724ba38140b487511b5a40146b692ad1cbd37e66db8219211637e46128763039e1d442e88f8b04ad37e63a780a71b6e08648458d5700ca01ac3a885d10baa37e43b18c992222309c702808f0112073c0bd803d2236095c9c58e2f0ee2306c60287411f3a341c7568759185237ac9548d611dba) (ReplayFast.packedGroup 6 0x1d449fc8759257248843b7908b1cfa1d6c7678deb05b20b743b384a727aa508459e932f04961d24a5886f322c65254807914701aa3dec6ab8fff272e192c8ae5421a8ba292c3ae81fd257239f450993f913d641644e9875903f607dc8e290991b464a1c45b87511e5235046d08f2113021d6ca4e89df1c8a396c9b287671312442c9ad8ecf05ba0b7c16c934d1f6a387c7f089e31c8e39449e98f6b2442422ca1091a124122b0c54887510ec64ae425393d5094a12ac5ce8fef28ba1d7473e875b20b2274c7948a9b116e2eb43b78e43228e3814a5c94951ef60ccc1968f4516e6425c8ee8b7d2086499c9629278a3bb129c4ac8d2523b950860fe876325724fe43ac87510ece129c76782dd27aa50828a3c751228e49348074ecfa8ba292c9fc875903f607dc8e290991b464a1c45b87511e5235046d08f2113024d347da89eb0eba07f43b192b91cfa284c70f8fe120b2274c4f18e471ca24f4c7b5875b293a277c7228e5b26ca4884721908b1d9e3dec4c4910b26b652ec9a591470e9e029c8b4900f1a7a49349cc948d12b21d9c5ce8763243e355c904945d13124ae473e875b15362eb43b7947f219a386c6dc9021272e09fc7ff8b3d23ba425c7a292a122d635527ffc763297e3ffa8eecb7d094a12ac9048a9b0ec65174525876f23ba410c9c9547f8e9219ec39e8b3d16fa2dd4a3f8f44a2d307f43b193f90eb21d4484594bb26961d3c053945d14961d7495c8e7d142627ac82c89d303f607dc8e290991b464a1c45b8f291a82368479089810eb652744ef8e451cb64d944c4910b26b648247678f7b269a3ed470f8fe113c6391c72893d31ed62a6c9108bad0ede390c8b48ffb06ca4f54639876728be25645be80d704fe0b9c17084a5173a3e447a29097214e1d2433d8b3d16ea344c9b68fc3243e4514727937aa14f2e745d687590ec651743ae92b91cfa0d946398f911e8a425c5be91470eb6416454d876f1c8643348538d5707b649349cb90291ea2413c90f92d117f2333489f913719e2344c818936d0b162cf2853d0cd094a1d3c3ad945d0eba41643b78e8f0eca429c24a8ca120ba1c0c8f24ca19a9e1d8c8b08e7f1dea16146ef906b0cda32848198ee92739429e3b1876f28363adc8538f811d96505a7c8c4a50eb61dbc377873d1c6e359c9cb8e7f1aae3e4475b54bba8ba292c3ae81fd0ec64ae473e8a1327f227ac3ac81fb03ee471484c8da3250e22dc3a88f291a8236847908981269a41644e989e31c8e39449e9875b293a277c7228e5b26ca46844c4910b26b648245618a911d9e3dec7da8e1f1fc23dac7f7924f153648845d6876f1c86422ca5594bb297252c459e94131bca45a47fd836506d64f543b3895916fa1d3c786827f05ce129461f9255014e2e7467480d7223e487c545936d15462afc6df8c9319e6435484b8f450dde1cf49858d67295e3c1286acd1316ea2dcc15090d499272eb48668f5f0cf6324c7a2511f8eb61d647c08d09223e131c05c92a120e244dc7a284832775504e3ad876f195e32ac653929d092a504a6f2d22128ba1d746f28751149607f495c8e7d14264fe44f5905913a61d640fd81f7238a42646d19287116e3ca46a08da11e4226043ad949d13be391472d93651312442c9ad92091d9e3dec9a689e31c8e39449e98fb51c3e3f847b5908b28b239b28eec7630c963494252945d149647748668cf119f619f42c38b7526f6344c8a28fc2a3bb1d8c3258d25094a5174525867b0d062dd467d8d130a623f0c9e89144a4ab12945ce876f28ba1d744ac8b3d1c0a26247bd8763257239f43ad924f14262a6c5258bad24aa38cc9d794c11c6a49e4565923719da19149238fdd27223f0c5458f6915463b5c55f8d3f1fbe3fa48cf90971e8a0cd439e8e8504a63a848355255a8ba4ae473e875b175a49543b74c3fa8ba1d8c95c8e7d0eb62eb43b794cb21a24952a2cc75129622cf4a5d94ab28ba1d743b192b91cfa1d6c82c89d31e5222dc5d6876f1c863e8c77e876721a2516492ad2551e8a1bbc61f54598ede1a24a2c5255894a51744ac89890ec64ae473e8a9b14962e7484b8b7d20864e4c13f9254a1a31a5c29b8ff6a7271d6c9d99279274e344c96293929bcb129c3b34d3da28e34f2767d45d257240928a3c75b0ede428c8a353f9a8ba4ae4a334d3d8ea234f48075221a1161d9c5be922103fa07dc0fd91c52132368c82393f913a2378c6d389591b524ae4a2e875d1496527c4c4875b14264d0492789e312fe3ee472b8fe113be3f5c72893d31ed63b3c0aa8ee69d9f284c3ad87630ea21d5ca2e875d1312292c25292b913a22e7484c8da3095622dc721875913d63ca4a3d91f7096e4b047228d4108a611242498e1b1c0a52e4a588e5b1b423c8473794951d9e2cf49b2910b1ef62ebc8d0935b20e241447f792091522428496290a315864ccc68990971e8a0ccc39186f9232a3d446f28cbb07be43448ee53279bba4c9ca415383a4c2344c84b8f4527061d0c79e9275967a49d29fcce1d0eba416491082af03fa1d8c3a881f70ece422c7db92b9094e4974a568243201e4d2c7fd93d50e9e09ec0538f0126023b845fc926ca08f411c3ad8e1d257239f2823c7671c3a1d74823875902aa3b9a823c767208e4fe4702925ca7f31d5c910875103fa1d8c16f82e721164d2c3a78fb7014e4fe46cf8ec6a08f))) (q (q (ReplayFast.packedGroup 6 0x48c43b294d7254d4aee9148c0724823edca3187711e321d5ca1582af213e38743ae876305060bcc161875905820afc3b38ffd1c623eb495d82f5257251cc73c4e3185063edc78c875728560abc71880d317ce2fe498090391a0e1d946ac8e8f1c9e50ba603d4630ee248a47db942b1e321d5c70e875d055e1d9c2ea8c0729063fec1b5874f191a029c95c8ee728ce527c5fa80cf1ef61d6c8bf91ef1c9e0bd496b8f22980f49743b354639f6e1d9ca31874f180e17541b5948324b9301ea31874f297a1d9c3a08fb71e321d5ca158e1d055e1d8c14182f31bd6301c3ad9015282a3dfc96b8e5d287a4b1492181cf0eca3a3c72792ef299e39e42e283291f763e0c12a948328120d9c9ec4f838eba08fc30a8f832035490e603875b28c61d3ca0a92c528563c643ab82af297a3edc80a943d1efe1d8c14182f31bd61d9c3a0924306624a341b383631e923ebc77c85230c2e39fa921cc070eb6518c3a79415258a52f47db8e5d28564b5c7bf90151e321d5c157876305060bcc3b3874104ae490c9f394c90c3a4a349e28e7927863aba603d42b1e321d5c157876305060bcca31874f297a3edc60382cb183a3084163875923b641946e28ffb201e4fa499c90d304ae38cc10c905d0eca338429e9040a3b750ac78c87571c3a1d747db8767039e1d948ed8ee71d1e39e409a82ff1f5a479a603d42b1e321d5c70e875d055e48a43b1828305e6518c3a794bd0ece1d047db8c07039e1d9474791db1cf2377c17f92b91dce3e5c6fa8f830eb23fec809900f27d2434a8edc767048a4972603cfb728c61d3ca5e8c071c664052603cfb7180e1d94747942b1e321d5c157876305060bcca318e7923b60bfca4b91e7210230f47d6829b18920a746e2909b182635f2a4bcfb7180e1d947478f190eae1d9c70e875d292e3b9a603d42b1e321d5c15787671f6e518c3a7876305060bcc60394bd0432446c8268d111e1e38c48f38be701e2341c6858c1318923712787d2ad1e1e3eb2826d42b1c3a1d74a31874f297a1d9c7db909f0e1e4ae4a394c07a97a38743ae940d213e1c3c95c9472a8c748a47db942b1e32518c3ab8e1d0eba0abc3ac8d590d5a32347fe80a70ece1d0495c84ab094a3b9c6038f7b209a1d8c8758c670baa19341e4900f0dd2359c73d92cd0d1e4bb48ab91270eb64174a4f8cd719a6382aa31cf190eae50ac70e875d055e461c0538c8d0ece4ae47739463022e49b49f2911ca453129c3b34fb79f6e50aa646c757055e507c8f35243a116490c75985cd2226455a78cc7511b5a3c6464686d9285648a43ae8e0520064b5c6f486c70da61a4c348868b1c364ae49db875b248a4b043ac8d77218a44043a78d6b279e533424c87651a763c7c3b3829718f61dc47428e612816377c77c53cf8d2234a468686931aee4f3c3ad8dad24521d746f486c70da63adc6fd90bd1c8249a469d8cf51fe6382a934d4c724d21d9a85ecde90d2214242828f47298e42f43b350c59e3232348628de91c0a1d449db875b25821d6495c8dad0db2520c7fd90030da61a4c3488e1b0ec649040fe8283257e3adc84f82f3255a37ec1618d3b19ea142467c53b7a5723c64914875d1bd21a2c6009025188e1d9a862c4a70ecd4c0e1b28e7e991b48a499b875c9e331d9c78c92290eb93c6699b90591e3238143a88dad1ae2524c8028c8d1e9611443a793fb260643143a0875b276e4cb2862ceab21894cb63a890591b5a4cb47428e0508a21d3c9fd92ad28564b5c7738ed302923e840b48dcd1be642ec0678edf1c414ede3a890591b5a35b47735303a00a4ab4a1592d71ae21dc47b28d6d0eb6389c96c8c3b05c60b6c98180d29e333c643ae90590ece1d1c9db874f296e38143a88dad263a3a3c3b28c270baa19349f986e919a24fb2a5bcf19257205ac3ae542b8ede50ac63887470ecd50aea158db70ecd50ae3b7942b0eba52dc3448e1b0eae34b43a8921329ba381499b54dd8ea21dbc80192ed1f464b4ca6e52cd9ff60dac9ea874f04fe029c96680d6a96f52dc3ac922925723e5aa5bd4b729461d6c845876f0ee231b439d8d55294e1a2c3ab875103fa1d8c17382e5275a467495c93d4a33b1d44909900ea9475174a5bc7591c3a52dc16187671b6e386c36b82f305061d8ca518e052339528e3ac8d7725721dbc3a894a3227a1d3c1b5916b282952de3b7877118da386c3ad873b1aee3554a5b8d2b22d61d44a5392131d6d45ae8b593af1aa534ae3ad87710ede1cec3778d5518da1b643638689294e34ac3b38f7f258a45aca038f811df2316c6398f489a5735dc3ad8771296e1dbc39d8d5518da386c3a894a724263adaa5bc75b0ede1cec6aa8c6d0db21b5c34486ef248252bca5b91611a561d448018d6722113b3e68490d1a9964342a2ec76728ba292c9fc875903f607dc8e290991b464a1c45b87511e5235046d08f2113024d3476789d113c63ed44f58e471faa3f843ab8de30eba36b44c48e5713be39147e893d31ed648843b7895903fa1d8c54d92b9175a390c84594211c0a092c121824928ea4d2c6298e8f1daa2cf43ad8a150e9e3e8c1e983d51b0e2b2c72d905d1a9e125424c93651d8225cc9da90051e8e2e7434d8f4b25da348c6718dd5261636142768f4504fe250c7e290969b0b033c6c2931122b2007c00d9078a843517499b875c9d9f51743ae81fd0ec6) (ReplayFast.packedGroup 6 0x277c7eb88b7011e02247028f2923e21acc6a08e4f1b421d944b0821912f64a349b193d326ae396c9b2946921b6484c8f68ee122664ac46748ce71c461d2c3a38b3d1cc6499286dce1d180e4904a34915f249e4aec3b38db7131225648cb90991b4636a44bf8e5713be22dc3a88f291a8236844b0897b26c64d5c3b88f651f6e3e543a78dc71bd638945098e5b26ca2f6c4f18fd7251a4f4c70291f11c9e1d9410c80a72912411c7218f45011e02245cd8313175e425c86d874b167a499473192eb211e400a86dcfb70ea21d9c86d9087222151a660387671b6e1dc43a8915f1eca1d3c7028fb723e2393c3b282191f2a371c6f58e2528d23b9c9208c0722be493c95d87671b6e26244ac91972132368c6d4897f1cae277c45b87511e5235046d0896112f64d8c9ab87711eca3edc7ca874f1b8e37ac7128a131cb64d945ed89e31fae4a349e98e0523e2393c3b28219014e390c7a2808f011205a47d28d57236e3874603924122be1d447db876723e252d47c08db7211e46e47bd924f257626244ac91972132368c6d4897f1cae277c45b8f291a8236844b0897b26c64d5c5098e5b26ca2f6c4f18fd7251a4f4c7028e4f0eca08646e386b32912390c047808928da4bd48b88e3919d2335c71190170e962cf47314fa59c3a301c9208a130e9e029ca44919713123edc5cd876712b2400c807945f1f4a1d2c3a38b3d24ca2ebc9759096a8d3301c0538fb71f2a381490991ed18ea38848998ee928d23e3c7b0816917d1389660380a70ee2053417c8e251b1a373c1168ee505763c028afcc07011e022470287671b6e3edc3a8875b22be1d5c6d692d71b92524c8028dd10e9e3d2c95693fb25be1d648e98e350eca3e743b89047254e3e6498f8dc69f331d943a785d51f321d8c6a79103039e492406d8d6e9f3b3edc3a08f9d1eb235948458c98a5bf301c3ad92b91801457e70e875b22be1d6495c8f96a0a73edc32690529c4b03cc0328d7aa4b717549a5515f9c3a1d9c8af87410ee21d6c95c949ea2bf301c3b387510eb6474c59e8fb723e23ca46db8e0513122e6c8af90db0ec6496c3b886ad1f3a38946e38f0d0c92422c2e691131f624b7c05080a9014e4e9c86393fd267a2ebc84f92b928e54ff69208a15257622dc8968d41131225646cd8da31b5225fc72b89df1b4225844bd8f711cb64d949b189db26c23f9c9ad92090e9e369c9a089e31f723f847eb8e5127a63dac54e876327fa4d4c6d953fd980e086454e876305764ff47c98ffb052e4fa468590df21ee4db2863d241142a4aec4ac88b71b36368c6d4934113c63ec44bf8e5713be3f5c72893d3225a35046d0896112f63dc472d936523424d8c4ed93611fce4d6c9048ac31522369c7dc8fe11ed63fbc3b3877121ae2a743b18b3d1c0a1d945648e8f1fba2ebc99e90c7042e0aec69a8e21189e342c87b930d198e478459790df1a1a08fc81650c7a4824aec6d389591b36368c6d4934113c63ee47f0897f1cae277c7eb8e5127a63dac8969353218e3c9a96fc7670ea23edc92d87711f3a1ab46e390db21163c3488987631c4a38143b38fb70ee21ab46e392df1f3936cea168db313d6346c6bb90d2a5bf331495c945ea4b7301c3b3875b029a3b9a712c7671f6e1d447ce86490d5a371c6db8def242646e4a3883dd0e9e0ae46bb80a7211e38947fe925a9f5708640e78256a3a7301c6db8fb70e9609048e98fab0ee23e8417c8f609cf338148ab4f279a12346c6d94cc3a682278c7238e511fa22854722924f1986277a946ce511fa22854927928ca7932564a3b910513d63fb44ed936312f64f249a453798a424de295dcc0713a641644e851e795961d946058c0f229e3f028f1c64b08a6478a946c97b1ee14c5e3ad8521262d45366d0914ca41f36b4a58920f1d45490670e8a4a980f38743ae4dc19aee4f343a853a392b2441499f934113c6369c7238fd51fc23dac9048d952745518e70e94631c3637043ac84b70eaa533478c4dc18eba05546e04f198ece1d5c7fe9431260a4ab478c54639f6e1d9c3aa94630eb24974702875123e2393aa31c75d0eaa05547734dc18eba1d547738766a88f2a449048ac31fba511a7b8cfd926fa276aa23ce4324fe2ae490e9447157e3f6c7ba8b3f16fa1d9c6cb93d71682435c7f88f711b8138d63ab8dad1ea64b8285bcf811d1134ee3ab94a91a7612ec260875918021d6a6d8cdb1216d31b63b7868918d94ebe3ad9319275e38d2a15d247243e452a9dcd0991b4648dc686894b248e4ee2914d07109a241b2638c76f0e7631c28a4c6ef2292355291ac7570eaa52f4a0a923508a23c66283906ca4fb3dcc7ef50f98e7e43e2634c7510eaa52f488b941506d641b465b8f810a064c92952d2a50edd32066568c80a1973f449e94ff7a9923fdaa6dcf010e9d51b67bd815528da536a7dbc7550ea23edc95c94aca2731d8c80a8eb722720d9480690cb18d249f289ccf7f258a1dc489c8e7e9f6f3edc78c8757245250ac84581fd05ce1d8c80792b927a950ae9148fb728563c643ab82af0ece518c3b88c070ec6490414182f305860afc1608759251a479c95d86db0e8e3c9ca418ffb1cf24b7c718528d9c66405295dd4630ee250ac78c8757055e301c3b1828305e60afc9208fb71d6e427c8f392bb1ff64a328f3c757055e38743ae91e7255a02847d6906d2072)) (q (ReplayFast.packedGroup 6 0x301c7688e050d161dbc98d875b0eaa1d446d68dbd0ece4ae460087591ab2386c8b684ab094a36643a094cd1d124b8472e92ff18ee354c641924b18fe376c9158c5d1e921dd436a907f19363bda768c76724ba1d5298dce1d257240743a88dad0ece36643a092b90d261a447db8e0526361d9476890b723aa3acc9398f0d0c9e3fec06792ad286e4ad298dd31b1b321a2c3b786930d2237a43b38755094e1d446d692451c0a35dc3a092b91f6e08647988d0923aa3acc78686810c9a190c76a91071f0a4592798cc071e62512a98dc7671b321d0434586930d22386c3ac86ad0a4212dc7a8931b1c0a1d449de8efd185a1d9473a8dcca6371d9c92e87549b33301c3b892b90d2636647bd814d02aa1d6c3ac84b70eaa4c6c85090a321d21d426ccd2b9247d45b6603876f029a0be47aa8e20a6b349049ac53bd8ea236b46ac90b69b9b1dc46bb90a31b9a1bec9de916ca89752a4a254f559c3a3d543a88dad25ad41f696c8e0520f93fc68b38fe8a15b1a248f94dbd8e0a3dda74bc76504323a5a857cb9b1f6e2e729a6c7631d56441445b924123ee27b48cb90991b4625646d4894b12c226049a6949d13ca391c72893d313a2277c7228e5b26ca4684927897b13124d8c4ed8fed1fce4d6c9048ac3173a369c70f8fe11ed63fbc3b387571a824e447b48ed71a7e3f7c93f8abf1b7e42bc7f49185248e4c54a5e84511f4e4ad2857c7670ee2435c6c88b7d215e36f48568d971eea2d0c7f88d13267a36645d78f3d21f249d26fcc8b71a813aae8af925d0ecd48bea6593aaa0fb387483e515f8ea238148af922f0b9a17147c08eab282a37e2917cc0722be1d9c91787670ea238948ec87591aee1d047db8e171bde49343a786ab1d9a029c8298f0d0ec651c495c80cea3b33edc8ec4e179c4a1d9c3a08fb71c2e301c8af90070ece3894a4c8baf1dce301c3b387411f6e454470281691caa19247048c79255a029c65ad3eb20d939563b387411f6e454470289890ea2395495680a70e9e52f488b906d196a40bc7044e55980e49044ac91972132368c3568759220a252c4b089ed25760524885935b14263edc5cd8155267a05440b4924f1b5225fc72b89df1c8a25ec9b189db1fda3f4c9b28bdb13c6369c7eb8fd51fc2330c9e98f6b0ea238146528e4f0ece36dc96b808f1caa46fc7ca8b3d27de2a6a72acc07248232947278acb12b2465c84c8da31b5227b466193d3249e25fc72b89df1c8a1d64882894b12c225ec9b189db1fda3f4c9b291a10292442c9ad920915863f74509815517b6278c6d38fd71faa3f847b58fef0eca1d9c3a088b71f6e2e6c5be874f297a505488b8e55196a12942558b3d1bda1d8c88d91d725e2046c6d8889f23fd37b63a7836b1ace40346f68c611cfd3e56603924112b2465c84c8da31b524aec35689ed19864f4c927897f1cae277c7228759220a252c4b0897b26c6276c7f68fd326ca46849048ac315222f6c4f18da71fae3f547f08f6b1fde1d447028ca51c9e347c3b38db725ae3edc7ca88b7011e46fc59e9113282a3dfc96284a509564fbc9998b2f166250a41178f2ea7df1d940e7817b27de475c14b93d1017e2f7486451bf8d5a37ac3a88e05194a393c3b287671b6e4b5c3a08fb7299246fc80a8e0d0ec5444e9208acb257642646d18da912fe395c4ef8e45129625844bd936313b63fb47e99365234248245618fdd15222f6c4f18da71fae3f547f08f6b192e4f349d2d429274946fe3b394c90b1646fc30f5007a2be38143b38db725ae3edc71292ed0eb2401c8ab94810e9e444c7004e0d980e029c3ac8f7d223600f414b929327de342c0b4923ca2271d9c3269112a00f301c3b38e250e823edc8a8915f1c0a1d443558ecd20a6192470490070e9e52f483692b91dce4ab486186f91c19401e3b18f0d014e00f495c80cea227301c78680a70ec600f406980bb011e1d9c6a794cd22261d94124824b200d526660387671c4a1d048af92b92931401e80391c09c4b301c70287510ece389488b94d7257251caa6bc7511c4a37bc702915f297a1dc4a6b8e1d180e457c3b38db70ea238946f78e050ee2522496b9117208e1d947a08f651c4e3b6c906907b180e50548508def297a39746db8fb70eb247c492d90d31b8e39543b191331f562fcc7734f65980e3874920915f1c0a1d9c6db87511c4a37bc96b87711eca1d947a08acb257626249278bdb13c6369c4ac91972132368c6d4897f1cae277c7eb8fd51fc222dca5e8e5d294a4f346a08da112c24a349e98f6b12f64d8c9ab89db1f6e2e6c7a28baf212e50548508e43011e02245be8299228a4e449b08f691fa63b5c9b291a11fde41ec3ac89eb23e2496c8698fe51a7e403c72a8763153a4d6c7fd8b3d266a028495c926d293e3ccc5098fdf288d41ee70e92b928cd5296a0a94a51bde1d9c6db92d70ee2411c7db8c0b181e0bdc113907b25f652cc3b281b72716374472a54b3a97a37bca6b87709c4b457c3b88f651c0a38946fccc070ea21d9c2e28df92965389670e8c070ea2457c3b38db70ee23d943a780a71f6e3e547028dc71bd638943ac8d7728ce05546c68f2f1a4230241168e4f249a31543b290ff1cc9389670e8c0724821d9c6db915f0ea21dc47b28fb71f2a1d3c6e38deb1c4a284c05394891c864aec4c4924f17b6278c4ac91972132368c6d4897f1cae) (ReplayFast.packedGroup 6 0x4414722894b1cb625849b2910b23424d6c7f7920922262b0ca5e845106d645dc8368cbb240d48a63ad87511b5a37a4a3d8499092648a473f8365079e3cd268bd297259e330e3ad8ed10eda26243a88de919864b048828758a8bb301c3a88dad0ece3a146c492c925721294a488c01295a1d6492f946a9d4342bc75087671da21db43b78baf1c36418c7cd8deb28ba1d8c54d85871a2e1d9470282190ea2262412b8dad066209fc99e84a712b2460c14b9145198636f4a484cc3a48239a499f934113c622dc3a88b3d1da21db46d38de90eb6284c8cb924f25823ee484c897f0eb227b47f08da31cae35dc661894b13be4f4c4b08e451ed6442c72d935b26ca48248d08ac31fde45dc68f8cb7234a444a8c1ce1b259551767688e1b24354a5e3b38e851da21db470d8743252e41fc2c5921b0ec54a5e603908504964cda6c4cd890ecd462e8338495231641126c4cd891c0a49726c4cd89167a1a6c9678ed10eda4a5c8458de303f607f40fb89590ea247143b187671b5a12ac742873d25721294a2e918320d6359c8a691a5213e448c3a7925f0eb235dc68491090d7240346868ffb1a524caa8a6d0af180e49047348ed10eda262484c8da31b524d044f18d910ece1d443b18dad153622dc34d90df1b4e530c38793cb1a124bb45d68d41243e1d644f6933d212e45348828cc31c8e26049e3939127a63f5492e89df1b562a4c7f094751c8a4d8c7e78a151e16276c66393651fda3ec45478fe7154e4d6c6ca5183980e42bc9208d89252e3b443b68de303fa1d8ca2e8767094a1cf474289890ea212ac6d68a9b116e25640fd908b0d364b3c7348e1b0d02357432291831f621bac7848ef91ef65254a6894c30e1e34249768bad28ea487c3ac89ed267a1d6c50a91051f9953463a8909f20ba53446fd8cdd201a3ad468452979b121a6c9678ed10eda386c90d92970ece42143b18deb1d0a1cf4255906b1ace129475091231c66530c38182571a1218541988ef8a2471d446d6909f20ba534492f87591aee34247649109201a448c75ac36528b53626768873f0eda386c3b38e851b12418c8428eb49b13301c1259336a59f4b3c6c451d1824627aa6c4ced10eda386c3b38d8920c642148e88743261243828e8d1d10ece3b4463f876d1b12421470d8f790ec61294742948f295232bc6568ca9167a1d4445b8bf7225a2cbc59886171b321d6c260915722124ada6ccced11c363de43b18bf70eb24ae46cc52b7965e2cc430b8619195a32a43ad92b72142455c81e8e7b18ca318c81d4bf78ea20f1462952c3a586455a896cc07215e49044f68e690eda26246548cad225a42646d189591b521d64882894b12c2260472b89df1c8a330c9e98e1b191e36443b38f790956129495c906304fe3e6c65793cb1a824e449a48f0b26c64d944ed8fed1fca4d6c5fb8baf18024e8a5fbd241215e32a4656912d2132368c6d489891cd2330c9e99105129625844c08e5713be391465793cb1a824e44785936523424d249b189db1fda3f949ad920915862a449a089e31b4e391c7ea8fe11ed63fbc6c88a9b0ec61d9c7428b7d1c361c3c74787090e0643d45d68bf71df2321c99e90971e724ccca1c8dff262936269208e69195232b489690991b4647444ac8da91da21db44c4934113c631fc65793cb2952346c6d38e1b2116362459e921b03f6375445b92ed26a635043ac89ed1b4245348828e47198626049c88fd527a6395c6d58fe11ed6277c9b18e4513b63c2c7f693651fca4d6c9fc90af1c9a1c3c7478bad27e1393685792411b2239a470d8baf281a4e8e99e93a3212d36263b38c7f1c66346c6568ca91da21db4a5f87431b12162c72690e10eb619146f84d899da2386c90d8762a3a3129c3b3548fa15e49046038deb18fe32a465793cb2952346c6568ed10eda39a470d948f23a23e6c4c48d890e1e52fc7478bad167a1d9456581fb1baa51743a888b7229e4cf4976875913da441484a933728ea28526c4ce1b1bd63b448e887631f361db46ae948f0ece38cca548d1b195e32b46548d890d4a1a9c85290ab1c9a1d6c26092f929024adc8e48d5f19fa162c8184e4d9c3639346ea4d999802301a63fcde92952417463f8caf195a32f424c8f46a637113c7a354919c3a301c95c8ee7293e5242768d0af180e4904345876f0ece1d54253898912b23b44702931b0eb628546cc92b9175e1a4c3488fb71cd2369c6f48e1b22da30043a888b7267a1d644f58c471b5a35946ac8f291c3e3d543b18a9d225a35046d28fe11c5238846d08f211b520bfc4c093c71986277c9e98e451ed6396c9b291a11fde320c3b28acb05324e9c6eb934927224d8c7b489db1dae3fb469f8fe71fbe4d6c93f9209157e2b0c6df915b1fd243dc94f91851a162cf498a85d1297a3974976529fa15e301c9208c8315964c6c50a875b0ece1d5425392b90d161dbc60089eb1cd225643498ed1116e38143a88dad0eb235647948da51b5244b46a08da11e4226049e389df1c8a396c9b289891c3637a46238f551c521d9414c934926c6276c7f68fe726b648243488dd7274e4e447b48ed71a7e3f7c93f8abf1fb6330c9e991a1158636fc5488fb71b3235943b181cf1b4e387c7f08f6b1fde2a748b68d91253e2ebc99e90d716fa50b40fc8177260e437c7b693d71a76363c559845127f606e498a8c429907)))) (q (q (q (ReplayFast.packedGroup 6 0x301c9208fa10eae362c3b291ab281a2ebc56487511db21d647948ee101e603c44f58989252a1d8c3aa92bb116e38cc10b8d071a4236f482a8c1920464b3c3b3933d1a16161c7fc8c510a6214bc559925d1dce4e9c1238137167a285484a51ab980e38743aa94cd1f421d5c6c5875129824ae48d54d59a6b2344a7d0c7550ea23e843ab8ed11ae23aaa7d0c7671f421d542538eaa9f434ae470e8c070ea2386c90990591802527c81294ad0eb21dc47bd8fa11ab24ca46eb8cb30da217543b1945320ba38cca1e8e211c160bfc6698d091dfa448462f8f1728621d4405080a70e9e3af46fe93e924f6443aa29d4530ee1375e70e8c070ea252b499490251f423deca4f877118021d6470d92130eaa403c8018dd720fa517c05387670e9e52f433c8681282a3c44a48906125924d446fd4dd78e821d9a83ec6ad1f6d38b684c8d9b1c5a4f32a29cc7728a55246a1e9490a0ab4b647cd4fb79f6e4152752cfb71d4940fe15a876ca5ff0acc3b65409857e1db296cc2c10ed936f60fb876ca52f09ec3b652cf84fe1db2960c2c30ed9521e141876c9b470ab43b64fe185c21db276ac1fb0ed92f5e34d8bd6a1eb43d43b84e499c921d5a662ccc5201d4f561b893d4a82350443a85211a4223b52629cc530ea14f7e9ef876ea3f747ec3b751ada35a51ea9a5d34b0ea14cc6a6093309a6342bc6984fd5a4823f547f04fb9a4823ee47f04e1fa482387c7f04d9b9b36368a84cd0991b45432e92090caa76349049d8538fa4824e3a9b3d24126cd36263b7874921994c5e34c8baea36b301c8e692c7236932ae6558ca71aee4c5c3ac4ea19da2386c90d8c071d421d9c7428ed10eda36243b78e1b0ec63754a4392c10eb64b3c7028751252e36b46868dbd25b24ae42528ee718023dec3ac905f18a6502497f849524be327c81f52cfa4ba1d9a94bd0af180e1d9c70d92971da21db46c492c10eb628546ea8f9b20c62cf45d792cf0ea236b413f907d1bae364499e9097094e256473492b9180139a69208a9b0ec6491c734898917b6278ca3b933f12fe395c4ef8fd71ca24f4c5498aab1b4e3ee47f0908d116e1d443ac89eb1e5239146cd8e5b1b464d944a58a8f12c22a9c4bd8ac326c6276c7f68fe726b636545458b2f21be2a8c60e8d1f19662afc8e28dbf192e4d2c95c94aca58342bc6c492970ece2ebc96792c1142626248428759286a441499e8cc31fa2129c4ac4fd1a48233ac927919715361d8c59e8e691fa24ee468f90de998742bc8428d89175e1d9ca1a933d252e129c4ac8cc29fa3465c3b18ceb248e3f42842d241215e39a46d38d890ece4a5c3b18dd52582284c9278ed10eda1d444c48bdb13c63ee47f08e1b20c609fc2558dad116e465c84c8da31d42521c8428a9b167a2ebc9678de90a424a1c25b93a71e5225fc98d944526f2252c6a08e5712b233ac92389612722277c8468d491fae276c9ab8e5126c2396c9e98fe726ca4d6c8d092091fde2b0c7718c8f267a3f4468f91769dc71d8c76485211dc646547a884671a0232ec65b9037282e0f7c82e5379a6f234328e8d1d113d93f469208e692132368c6d4934113c6252c4b089811cae277c7eb924f12f64d8c4ed8fd91fa24f4c9b08fd326ca468454d8a8f154e2b0c6d38fd51fc242347f788b70ea21d8c59e8de927723f9ca14914126b6480c5458d4115464e4455f8f691b7e36ec76b8fe91fbe34fc7b989ed24ae1144a3d4dd5a15e49046ea924f1f6233ac61b8ed10eda4a5c6f189890ec61d9c2558d89175e1dbc910933d03ee07ec8e2895921162a6c7508b3d259e39a425286832582284c9dc8b3121be1c7438f8cbb196e40c47c4918a9bab42bc9208c071cd23b443b692971bc626244ac81f703f6471484c8da31b523ec4a3b894b12c2260472b89df1b122ebc3b79221267a22dc3a887630ece386c3ad8a15281a37549018d41272236ac7b88e5b26ca4cdc773927d048625c409c8e209f6342bc9208e691da21db494b8de3131225640fb81fb238a42646d18da91b122ebc3b79221267a22dc3a887631c363ec44bf8e5713be399c3ad8a15281a37549018d411b4225844bd8f711cb64d9493ed241180e262484c8da31b524d044f1897f1cae277c7eb8e5127a646846d38fd51fc23dac45b875121162cf495c9337295a08f4597934b24ae3cfa733d0af252e378c6c48baf0ede488499e89591987301c96092b91a1a1be43a88a9b0ec64b3ca568e19198646d4a6684d11ccd4b0660392b90ea23b443b68de9180252b49608758986f3a8433f87669e7f49044c490991b463cfc4b08fbd1b564d8c4ed8f691dae3fac7f38c3726b627ac5489371220a49f2750d0af180e4a5c3b38e851da21db46c4876f175e4b3c70d8ea120fe3574842934503fa48844ac8763267a12ac3228d0d094a3c2499b9491048647e2784d24125723b443b689890ea236b40fe8a9b0ec622dc59e8e690eb61be478491f50a42381411e875913da330c597910525f24d7c7e14ea18ece3b443b68ea1210a1f5c9444ea1a15e490494b8b3d0ece3a14768876d1b121dbc5d792cf1cd2369c750908b1bc607ec0fe81f7244225643a888b7238a1d8c54d933d095642642c285871312368c3b28da92682278ca2e875b1426493c7dc897f1fc2395c4ef8fd71ca24f4c7b58d171c0a52e495c84a523ea48a43ac89ed1aee) (ReplayFast.packedGroup 6 0x277c7229367234225ec6d38fb91ed6368c65394cd0eae53149a98b3d1c2a4f2c18c8baf204a3d1c45b933d1a824e446da8f6913b63fb47f3935b15224dc47ef8d3f13123b5a653cca5257239dc3ad94ad194e1d947278754994f4ae46538e1b1cee1d6ca568ea31e1a30ec14b87551d56362c8fb92350eb24dfc3a74ca79d46386c3aa87671ae2193c6c54ea39d46386c3aa8eab094e1d9a68fcbf11af53ae695c94ac9d47362c18c8baf289230ec70d8e770eb6284c8cb91f721321d644f68ea30eca0a5c3aa89890ece3ae46b8924f17b6252c4ac89e312c2391c88593b126b639748fb87590eaa35c476e8959249e3ae43b3898913da1d5c8cb94b51a3e329c7a38771267a420c7028ddd246a1d3c7ab87631536478c45b9113167a162ca6492910e86126495190e09eaf521c7ab91d6a1071d5492e8766a223521c8884ea39d464ae48114ea3a96a32a46528e0525c21d52a62d4c51d4547166cd894b12c225ec9b189db1fda3f9c9ad91c51a0e495c8c28d15210542be8579446a48349049b54c07980e38740b554c7a98e301a773cee7180d49de9209276a70742bc9c14c93a15e324a720ce41180d30066008c06a0b3416460351b1a362301a60ccee7180d39f670e8e7ca43348646034cc7a482331a68ad2411a2952266038e1d29113e5e70e8f969edf3dbc60354679c3a519a80ece1d2039402670e94669c3338646035299a532301a9ffd24127fd4d6e920935a9f8749047e15375a4824dd299ed0af26794e1e9209386a25f44bc60352e9a15e4ba28cdce1d23354b1e9638c069ce338747384f7b9ef6301a7facff5180d46169209184a12f42bc84b4fe3a4823f8a72cd2411cb13f7e9208fde9cbb3b9c6034e8d9d1a301a6b4cd69180d378e0a68c069f430394603525f811e301a892c089180d35b66b68c06a80305246034ddd82d2301a7a3c155180d409e70e9026a04b387481250239c3a407280dce1d203539de6038e772572300273bcc070eaa39dc81187511b5a41647a38e1b1bba50046b891249e8f301c3aa902320b21d446d687591e8e497c3b294cd1cee3e8494a90630ec648846f187710ece39747509009255a449292fcc071cee1d5481187511b5a41647d082190ece497c94a906318323c9476a92211bc633643ac89eb1baa402495691249bab42bc9208c072576378c4ac91c5213236a445b87511e5235046d08f2113024f1c4ef8e4520b236b47a387710ec6369c6ea8d2508a61a6434f8e5d228a4d248d68baf281a4d4ca5e8a15267a341c4c4937d26ce387c92b934113b63efc4f18fed1dae391c7f38d3f21964d6c7ef8f6b23422a449b88b3d0496497266ccc070eaa1d9c0a48ee6a6bb48849ae51119e26444292fcc070eaa1d448118dad1cee416470d8d7120123774892c75125721264a5680cf1ff6331273bce1d180e1d5481187511b5a416495d88b71f423c349679297290e32443b18a9b1cee386c6d18d7112b2449492f875913d63ca48048cd923ee366c6ee8453142a4a1c9d3897f27c6278c72393c72762277c72292b9293e4074a568089011e314c1e98e3515963d4c3b280d71e6626248578d910ee22df43b393ed175e4cf484b9369167a1d0c2c590e0a6d349049b391a115823f7495d8da71c3e3dac6cd894b12c24da45978b31228208bc92b91c51ed93d4e70e8c07248242bc92f87590ea239dc70d902320b21d547d092b9295a521c3b18c5307a638d45659025029640740478089293e27ac95d8da723ee285470f92cf252e324445b8f291b364a1c9f189e31c8e4ec47b58d7112b236b48048453274e252c4b0897f1ea644943a78da31536484401b85cb0b9e3b2486f9427167a3c749f68d4123022ebc9c88e98a4bf301c3b3875502923b9a892cc071cee386c3aa902320b2449273bcc070eaa3e843b394870ec6408c3a88dad20b239dc92f87591cba3d1c97e8771029a3b9a7a3c4b908923d1a72ec7511b5a114c804869f241e39746298dd925d9483e702925ca5fb1d543b392fd1c0a497297ed0af180e49047d092cf0eaa4a5c64888b70ea2497c3ac8f291b364e9c4a5902320b23a846b8895912c225ec4f592bb250e4f8c4f18e4723ee28549d891251cee1d9ca438a9b0ec636b484f8e5d18a64bf41e98fa31dfa1d949078baf1cea39cc68f8b3d267a26249b189db1fda3b9c7f3813b26b62314889525f980e1d543b381491dcd39de3aa84991ced42269108c8e9cef301c7d092cf0eaa4a5c6f394cd0eca3c946858d1d0ece521c3b190230ea236b482c8e771bbe0be43b890890eb240247a38ea10d3e4ae425294ad18a6497c902860d1df9422660387550ece05247734e779f424a5c96787551bce53343b28f251a16347471092b9180e38743aa90230ea236b482c949f0ee2402434c8ea09e4b0bfc79250238eaa1d447d087571b164a54909876320464ab405380a10e9e52f473b876521124a5c7d69057254942267d087571b16422495c87572046029c3a78fa11b164a543b18751295a4d2a811c7671c3a408c3ab8fa11b163b843aa901923561d9410c8325026a3bcc8125019980e406409a8ee6a54b3e843ab8d8b05fe4a9419291ab2839408e3ab8fa11b163b8407887552046415c3b3929728fa312c7fcd2b9094e0352811ce1d0eae3e846c58ee10eca46ac8118e21026a4ae48125023a15e)) (q (ReplayFast.packedGroup 6 0x32126f3d4c51c2a1d546538eab1da23c6473b8de723f24fac24a9050a7d73dec95c90249e331d5c3aa8e770eb63c6474393ea9c2b1d54a628e770eb6329c70a87b11d121dc4a288f151596284c95d8959232e42646d4924f12fe262472b89df052e0a648a2894b12c225ec9b189db1fb24d9c6d393e313c63ee47eb93b11ed6486c3b3925d094a22dc9b08fe726b6418c11e824b165e2cf46de90591956333c3ac9227269a4f349e5914f274a50ec99e8baf0d3648ba9a6cd1d0eb61dc482c8ccf13da1d643b384ab15364aec5098959269a3f0c7509317267936f6a62876724ba418c1258b3d047a2cbc6de8f15159639dc50992bb12b21d6c8cb90991b52493c9f189e312fe38544c48e5713be3f5c9d88297053245144a5896112f64d8c4ed8fd926ce468495c93611fce4d6c9048ac31fba2a4474487711c3252b42528e5d194e1ec4a2890d71b22369c7dc8f6b1fde486c3b184ab15362f8c5be8757260a3dfc9628f5b26662a2c99e8d1315462ebc6988abf1a723f6c6cb8b4124b22cfc7ba921d1572453c780874f289a445c1b593252269418ea628e77142625643ad924f232e38544c492bb052e0a648a29099129625844bd936313b64ae49b08fe726b63a243b88e19295a1d9c2528e5d194e1ec4a288f15159636a44bf8e5713be3f649b38da727c6278c7dc8fd727623dac90d876309562f8c8318f9b1e1a37ac82f90571cfe185c64f8d67165e2ad4a1d5057a98a3a2482b8baf267a1d9c72e8ca71f36474473b8a13257625643ad9197213236a4927897f1c2a262472b89df052e0a648a2894b12c225ec9b189db1fb24d9c95c93611fce4d6c90488b70ee23864a5687b128a2486c3b18be320b232046558ccf1d921d64090889f1a824e447b48ed71a7e3f7c93f8dbf08a231a491a50579c2a329c62090571a3a3e6c6f590631e1a3a243b88e770eb64ae470c94ad0ece129472e87b128a2486c3b184ab17c643d439e8d671cfe320465586991d9244e49d58495280939fe3ab9305242a39fc1b2900e9d1338543d894c51cee1d6c653921b0ec62f8c3b39221211231047cd875920ae37ac74492b91cba3dec1938e731c92028482c91ed1dc22fd47fd900f0b86172c90a92c29d133814a58901b065e095278ace150f6239dc3ad8ca724362f8c3b38f1524423e6c95c8e5d295a0c9c7478e729e2b1d8c3b38587299a12ac3b894511e2a4ae425294ad1c9e3a2480a85c31d9615c48184f158ee23c3481092b90cfe19e470c8f149c2b531473b8a13257625643ad91972132493c653921b0ec61d9c54d8be30eca533470a8587299e4f2c75c8f2b28f2252c4b08dc325de393c7478b3d243e2ebc9ee933d116e35049c88d491312331a9eecca724361d8c73b875b0eca370c72785c31a422f8c74792d70ece161ca6694cf1c2a488484493dd20c61d647868efd21ca4b1ca6d4dc38ece381492e4eb9994e486c3b187670eca161ca6694cf1cee1d6c86f8cad1d72393a795c7670eca3cac6e18e0524b9370ea628e770eb6493c4ac9197213244144a5896112f6329c844921b15361d8c5f192bb14264bbc7278e8f167a487c5d7933d13124d8c6634f2b8ece26249078e770eb61d9470a8ca724361d8c3b38587299a533c3ac8efd258e1d5c4f584ab249e2a6c5f192bb232e284c96b92ef1c9e3a3c7449015167a487c5d78e211efe4b14a1e8c4f1e5648843b8933d1b864ffc3088f629e573cac6208e9ea58f1d6473b875b194e486c3b19059096e333c3b892211f3637ac7a892c718a5533e3b294cf22e9489e14b8299244d333e3ab947b23ee11242298ea09b7f22dca628e7714264aec4ac875b232e42646d489892682278c3aa924f12fe395c4ef8fd7276244144a5896112f64d8c4ed8fd926ce46845618abf1b7e369c7dc8f6b1fde1d3c653921b15362f8c62090631e1a415c70993151ff640346678acb23ce456c6e0918497c7329c90950e3a1c61d5aa62c767094e1d52a0fd41f1dc14c167bd93051ffa04dc71c4c3b8b8a1aac7db4ca78eaa329c2538766994f329c18c8baf062230eca248e1b298a1d9414b87551d56368c6c58be30e9e1d5473b898912b21d6c8cb9099228a252c4b091f713da442c9ad87591dba4e343ab8dad1d56493c565876514261d9c9a98df927223da476b8d3f1fbe49fc6ba90492016114c22494c7167a44442c5919b1d0a1d0c83f8f0d1ff1466e3b88f4723364b041208dcea22344443b14d75a6a62b2c4ac9197213236a49a089e3249e25fc72b89df1fae4ec47229367234248245618fdd157e3f6c6cb8da71f723dac7f78d770eae3aac2608d751a121dc499e8d2123ce424c68388b71686495c8e28f75153a487490f8fe297c7386c3aa8eab1b1639dc3ad8767241e48d26fcce770eb6465c6fc4d759e8e4b046ba54c79cee284c6d389590eb6465c84c8da92682278c7dc924f12fe395c4ef8fd727623dac4f68e4526ce46847f7914512962584885935b152248243ac876708a611246fc8e6f27223da476b8d3f1fbe4dc4a63933d150252247a3919b25823dbc857902517c643b45ec9180a98b4ae4a6254c795863fbc5be876724fe4dc47f48abf267a36fca63935d2706521c54d54c59cee284ca2489590eb6465c84c8da90eaa493c9f189e31c363aac6c591f713da391c9d8897f0eb244144a58961293a) (ReplayFast.packedGroup 6 0x3d428dec7471ef63fd47a391bca21b44546d7876f0eaa07e488689591d561f7c344868726a61d9c6f78daf0ede1d54a5e875b253a422c90793f90eb24bb49d790c30c863c629fcc7670eaa36bc3b7875b297a37bc9f3920f142626249278bdb2576278c8cb90991b5225fc72b89df1fae4ec445b929d279635046d0896112f64d8c9ab93672342276c7da8fb91ed62cf4845910527224d847b48fe71dae4d6c54893f91e7e4dc47ef8d3f13da3bf47368349068a3eca9fccb7d0ece1d545d693f925d1483e3aa908b256a190c7db86b30d521d649fc8770a21b44343b35115a11644546f78f130eaa483c8868766a41f1d9c90794011dcd483e6d7876f1d561a243b38759241e537288ad1151b5e3c4c7688db70ecd44563a78755222a1d5c66d908b1a46484c78987671b5e1dbc3ac8eab0d125374702901b253239c2691d1150eae336c8458daf0ede07d47808d231e2639c470294550e8e1d9aa2ac7591b5e4fdca2a904b08ea3eda738c7591b5e39c480d87711ef631b49004daf9b5e39dc3ad4daf8ece1d5425387670eaa483c6d787671d4a1d8c844920d0eaa3aac6538f4f24264b5c71487472685483632687669d4b3a9490687569d4b3a946198c311b5e329c977874f1d7a38ea977c75525de1d9a752c7671d4a1d3c97787549e331acc7db52efa112129c7558ca71e9e483c88b4ea5a11236bc65387550ece3a94755921325de3c6487d920f25ad4bbe6d78ca71e9e484ca5892ef2522353c74b4f19a41a1d5c3b38ea5014e36bc77090890eaa3aac78c8ca7239a3d3c909803d1cee411c7428ced236a4b5c7be90149d0b1dc43a08e85277e1d6407592931a1634a486c92b91c31411e6d7920d0eae329c8c39089208e47a47748f011f5634843b28e4f1c0a4972752c4a70ea94d0e82e93431f6e3a948018cd121594f46509895913121d543ac89ed220a4a4c722894b1a164d9c4b093d11bd3442c9ad520d8ece42243aa91619da2129c75552219fbe42ba844d089257252b2844c7551b5e329c8448771244238cc8b0920d1bd238a4a6194cb0e1a39dc90d87670ec646246b384ab08fa1d5c60c93051c824c0ca085161a1121dc482c9161199e1d628b0d0592442329c8b08f4f1ae145866d691611d6e12546f451619b5e48847198ca71c5239dc50992bb249e465c84c89591b524f8c4f1905921121dc466789ed1c8e4ec44bf910512962584a4e89df1c8a4d9c8d0898922164d6c9048ac3244245846d38e1f1ed63fbc6d7921b15361d8c6bb8dad297e2cf46f48493201548866d792131bd2125480a50899b5e329c84492210eb23e6c82a8ea1235a47a477991171e021d3a779ce33064a0c9c779923e9d43124c6f4500b8ee242843aa875720da141c23f900b1d421c3c34f8baf22ee4cf26d7d2b90eaa36bc6f48d8b0eae36b480e8507295a125475b501d9c3636bc6c587551bd21d5c6d68493201536be3aa8daf1c363aaa6d7cdaf0ea9396645b8e589bd31d5495c8de9203a381470d8ca7204a51246ef8d8b1d56129c3b34ddf9bbe1d5c8fb8dad0eb23fd476d8e33202a417424c91a2a8934ae48128f7b1bd2407470294491b4e386c8cb909912e64ca43ab8d7123ee36b44ac8eab0eb227b473b91051b521d9c7a38a1320ce46ec4a593e312fe129425587711c3e3dfc962896113c6527472389df276239147b5936723423fbc45b8da3194a4d7c99290df1a823fec9c88d4913b63fb47f3935b24122a4456192e10ec60d94a2d8f491de21cf43a18baf167a4ccc99e52e1a6aa521c08e80d09b474ae470d9449203a381481287571ae23aac8fb875913da368c7a388b71b5a4b5c6bb91051cee256465392e11f0234bc59e936f196248d4a439326a46b386c6b892b9204a47dc3ac8f4729962ebc99e901d1c0a2a6c91a8b3d116e39dc4f69449232e25643ac91051aee386c7558da31312444e50990991b524f8c4f18e472762252c4b09112a6df284c8cb90991b524f8c4f18e472762252c4b087710ece445c80a936f1efa2ebc4c48a9b267a444e885935b222534be3b28e05049a34bca648ff7202a494c75d53299bd2386c6c58eab094e1d9a9a1c5c5268537a63b38de9257240947bd94ad194e39dc909932923ee332c8288ddf25ae0c92665cccb23da4ab43c58cb4a653484c73b84ab094a37a495c9329204a3deca568ca70eb23d1c3b891eb20ce3dfc96292d7252a38a49cf87630e7a506c8958f809bd34ae48128f7b295a329c8e68f4f222e1d3c6f487571b5a4054a6684990eca51ec3ac8f4718021dc482884bf1d421a649654de99ef637a47439051026e507a994d2131cee4ae46539025204652b47bd92d71c520c949948ddf22be419c23c90a31aa5329e65394c51cee1d9c70a87551d563b449098f19190a379c82891f925ae381492e4de7994e53143b38e150eaa3aac76892131bce32143b18f191cee1d6c24a92b91cba52b499492d7202a3adc7108f77196e313c7c08d8321c63d1c75e93251ff6500a642c7551ef639726f3c7550ece379c7bd8e5c9bcf379c65394c51c2a1d547558ed11e32484c73b8c8520a24ae4a1e94ad202932166f38ca7242639dc3ad8c85287a45ea642c7550ece483ca628e770eb6385465387551d563b4478c8e392426379c80a8cb71b063e043b384ab190a4ae48044c858ee24c943a086ab06ca))) (q (q (ReplayFast.packedGroup 6 0x48de509875b249e25648cb90991b5225fc72b89df1c8a4d9c54d876317b63ed44f28fb91fae4ec47b592371a1a252c9238961151e442c553935b1b2931067f3935aa6933d1484b87711c86284c3ad924f17b63ed495d89e31f7225648cb90991b5225fc72b89df1fae4ec47b58da112c24d249b1935726ce46847f78b3d16fa2b2c3b28c41191e27ac885935b24122a449bd8ac3228a3eb47ee93911ed23b5c69f8fdf26e242bc93f8d13156a2acc7998abf233e2dd45b981b501ae3fa41538bd31501530e25394c2a4771d3c683923b1a3d530e6d78db725fe40fc3b794c3297e22dc716912524be2eb47af8f45212e1dc472192bb1b4e532c9e58b3d15961d947688a9b12b236a45be8cc50e9e029c91e8fd50eb62854a1394891a8226246d08f2126924d049b18981278e278c4ed89df1f723f647eb90cb1ed63efc4a0947927923ccc89b8d589f7f4d9c3b88de30e9e2df497f903f224a497c7a290971c864aec59e8acb0eca3efc98a8bdf1b26495c89b800f20e6344c8c08c9126c24d627dfd1a11fde1d3c45b912524be1dc4721905925762cf456587651f7e3b5c7f58fe726b648249c0938727524db44f5916722aa46429c0cacb24122b0c7ee8b7d116e449492f8f45212e1dc482c92bb167a1d946899137270246a47b980651fbe42bc93f914f23022afc7f84fd59b5e36dc7af8cc5247a25644c48daf0ede52fc95d94c3116e38b46d4924f27c6278c6d3897f29964f2c8cb8d411b423c84a4e89df1fae3f5497f93491f462df481f8bad1e8a425c3b88e43167a38cc7688a9b0ec64d8c4ed935721963dac7818a1326ce46847f7911313d64b0488293611fce4d6c9bd8edd238e344c663921f249a4fca8e3cf47116e449492f92bb15961d945ba8b73226e0a9c0759315025e3dcc7ef90af229e471c8c05113a342284c6d7876f297e4aeca618e2d1b52493c9f189e31b4e25fca6593cb232e35046d08f21293a277c7eb8fd51ed62eb47a290970ee2390c59e8acb15361d8c885935b24124dec56191451fba444c9209143262a34548c291529e0722dc8cb8d41249e1d3c5be92ff207e449492f8f45212e1dc482c92bb167a2b2c3b294891e0627ac7f6938f23422f847f78d13226e51e46a293152722019468a8fe526b64824857927f1586453c8c08abf1fba3fc66838ff1233d2f867f6938f0ee2378c8cb88b7224a497c72192bb17c24b8c8a293a9060a4d6c7f28fbd24ae4dcc772829f20692f8645b91971a82493c892925f1c864aec9c89361271e46847f2935b15224ea49b88be11cb13c0e3b894891bc6029c97f903f224a416496080e91e06455477490731b9e315409f8efb060e342c76e8fe11a0e04bc83a825700e2004c991523d96fa36bc3b794c3297e22dc71689591b524bfc81f912524be2eb47a290970ee2390c95d94cb27962cf47688a9b0eb227b49608f47220a48f44a591371312258468993411302278c72b8e4713be3914865912f232e493c88980e91ad23b7462c8c2aa25f256456587650eb62854a13936729124e1a662ced10ec60dac6f794bd19893b466d78ed11c361d9c7af87710eaa44bc3ad8de31cb944be6d78ed11c361d9c6db876f225e521c9558e050eaa4d543b294c1299a3a3c6a3902b28e2143483653559b5e3b4470d87671ebe1dc46db8d8926aa4b043ac8755255647dc82c903f25b238147898ec3039e341c5f891171c66095c1978e5c97e31d3c01e8bf0a0db41b495c90ee97e31d3c91d80a717e235ea897c767094e1d528aac06522a94aae3b3925d0ea935b63ab8dad1ad93b46768921a9cb34dcc72c4bfd92e248cc5fe4ec3839e3b0a768c755257236bc3b78ed129864aac89790249da336bc3b38db71da21d5c9d686c52572301c70285cd0b8a342488a875b1f2e39f481287590ee23dec77e8c771ea2505466d874ea22b4eb42e285cd249a36bc88a92b9180e38143b38db70ede1d1c79d8765039e3b443ab85d5290247cc8ab874f1a9e05ec053803d28494b4e3b794c325a63bd279dc76f29823ceca668d4719c632f29d6cdaf0ede1d9c6db8689275a484c95c8daf1cfa3e5ca5687710eb24e8497653ad8eaa4ae46d7876f275a1d6c3b38db71da21d5c34487471872353ca5e94cd0e9e1d94053803d02f6073c8e0905b1aa2355c83791591c7a52c4a574c399b5e1d6c9d68c390ede1d9c6db86870d121d1c7db8f0d0d86190c95a8679255a517c0678e6d28e23bf4a4187591d1a52527dbcdaf0eb630e43b787671b6e1a243a391151f6e48b43ac90010ee230ec6aa924d1cf2464a916c75b1b5e1dbc3438689245a1ad43818f81249a4112800cdaf0ede4004a35913d1d5152be70294af1dfe3ac288acdaf0ede44543ad910d0eae3c4c7088c71287d44367898755221a1d3c88a875b1b5e1dbc3b391611b6e274c05392b9094e00f40678f0d211a44f4702902723f640a4a318764a11b284c4c4875b0eaa493c5ed89e3232e42644ac8da912fe395c4ef8fd727623ed47dc803d019e066c54e8199150242341408f0d1b5e1dbc3b3874727ee422c5d68771267a44ec377929b20fa2cf43ac81f926a6384c9e85029a96238140538daf0ede1d9c6db86870e8e1d549fb875b22c23dec8fd8ffd2052019477f91490ee147ee7bd8daf0ede36dc343875b23f61d1c9fb91bd0eb2360c77e92790d66) (ReplayFast.packedGroup 6 0x386c3b78ed10ec641645ed943119b6355476c87591e5227ac77080f1175a4cf463a8be722821cf496992bb1b4e256481288b71af204dc09881331c5a4b549ea8a1512e223146d492cf1c3e4f8c4bf8d41274e342c4f18da12722391c4b08dab26fa3da49d893c713c2276c7b58e451fda4d9c7f391a126b63fbc9048ac32982427c64a89890eca2b2c76b916f1a7e3f047ef927ea9835304a5f8cbe9aab1d9c6d7876f0e7a3b443b1875b0dde3554a6592b9204a386490c926f1c724b14a088f7f19923e0266dc7671b5e1dbc768876320b23d7c70d94310e7a336c3ad86ef1aaa532c95c902528ce386419992190eb2322c806836506de517c71b875499b74ae473e4e8f8ee23a3c95c8e7c9d1f4f9c6d7876f0eaa3a3c3b28cdb181e303468d8ed10ec641643ad8d631d924ae4a6e80a12696403c7fd923aa9bb4f9c3b887671da21d8c81294670eb253748078fb52465336e5be8daf175a3d1484b8bdb0ece336c68e8e6f1a262564a3c933f27ce1dbc76887630ee2390c95d8da715361d544c48e8f26822b2c4f192b928ce39f445b875913d61d6c5098f291c3e391c8cb924f1b3635049d8897f12964e447b58e5712c235247b489df22164d5c76b935b26ce34fc9048a9123423f7c5618fef26e249fc7ee8b3d157e49842e7928b23094f9e95c94ac99b7336c95c94ac99b71d9c76887630ee2336ca6e87592572519a66dccdb27ce25643ad9197213236a45098daf175a3d1484b87670ede1dc472192bb1b4e2f6c5be8d27185e30d494b940922324ecc8a292171d3a4f8c4bf8d131296341c94789e312c22cf47dc949d12f61d544c489df26c63a3c7eb89db0eca2b2c9d88fd926c2453c7b59358a7cf336c768923325724092919c75b0ee21d9c6d7876f0ec641645ed8f7b1e8e48cc59e8d89297e1d242c593e70b9e535470d931920ba31ac30f900f22c650c47fd836506de4084786906b0eaa129470750218eb240840698deb24d548ce45b875b232e1dc47a387591e5235044f58daf175a3d1484b876f1c864aec5ed895924664bfc96792b927a948ce509875b232e42646d48da112c22604a4e89df1c8a4d9c6d38e1f16fa1d9c9d98d0b274e344c919939127c635244f189db1c8e3fb49d88fe71ed62a549ad920926f63654747898b26e9336e3b892b91cf935e66d7876f1b6e35e43ac94dd9b5e1dbc6db86890baa53725edc76717b6336c70d8f5f0ee2349495c8e7c9a4b1d5466d8e1b0ea22f6c3b78ed10ec62eb43b38f5f1e8a425c3b88e431b122cf495d8da71a4a2df44ac875b1426465c9ef924f213236a49f1897f13c63ee44c48e5713be3f5c9d88f6b116e3e9c90f924d1d9e32a485093cb266235046d0896112f64f249b18fe726ae4d6c9b38a9126f646848a28c9313d63d1c80d8e051c9d3b3e9268ec91d9d3e9e45b89890eb6465c84c8755249e284c3b38cdb1c361d445ed8ed10ec63e9c54d8bad1ebe3d1484b87711ede52247218d89167a433495d8d2516fa25646638e05295a406c7d08f470eb227ac7948f2124ee252c55189611bd22a2a663ccdb1c361d9c5ed876f0eaa1d6c9ef8a130ea23b443b18fa7175a3d7c7a290971b122cf43b88db7207e433482c8d25198e393c690935f289d331e92e8766a89f4aec6d3924f12b2465c84c8da927c6278c7dc897f1312395c4ef8fd727623dac54d8a9315563fbc3a78e43175a2df445b8d411b4225844bd93c9289e331c9b18fe70eca2b2c689935726b644dc9b39479262a469c7b9914f2441393e76887631c36393c92694c320ba47cc90a90d099b74ae44ac905917b61d9c3b78cdb116e1d447af8771286a3ca46cd8da9175a3d1484b8db71ede390c90d8a9b0ec6362459e9213257634945be9023295a519c73e925f13d61d6c50991971ac635046d08961130252744ef8e4526ce4cec3a780a7230e01ac77092d517fa1d549f18e8f13c6391c9d889892692444c8459418a6771d9c7d3875499b72f6c3b7868724361d8c3a88cdb0e9e4ceca5e875499b71d5482c8bdb0ece1dbc34387512572409466d92990d2e3deca56921324361d8c6788cef1d963e5c3ac8efd27e53b2e25284ab0eb63b2c83884951d6d4f563a894ad24361d8c9ea9456a5ab4a5c96a90209f6b4a5c9ea4bdb9b5e1d42790c7551312465c92787670ede1d2495d8f29116e350484c8da11e424f247f3935b12b236a44bf8e5713be25ec9b1935726ce1cf43b88e43167a2eb47a290971da21d8c2558a9b17b63ed44f28fb91fae4ec47b58b7d12862504a3c9145274e11a4235913726f6344ca6094cd0b0e513c2988cc7295615e45418c9d21614f264bd936313b625649e493609927465c6a089890eaa493c5ed8fb512b242646d4897f1cae27947dc92bb13be3f5c9d88f6b1c862cf45be876727223da476b8d3f1fbe4dc46495185a62a4612676cced19d6339491b544f8ea22a6c3b187670ede1cf43b887491c864aec5d68f45212e2cf43aa924f232e26245be8e4f0cf6487c5ba8cc71a2550663a89419232e426479488b71a8236847908a9b0ec6493c5be876720ba403c7bf8365289e344c6638a83243e156c8b94cc792b242646d4897f1cae277c4bd936326ae4d9c5ed8fb513ca3ee47eb93b11ed62a3c6638aa726d9513e5ba8b730cde19b4a27536da6da4f246204ecb8ec63e047659215282d)) (q (ReplayFast.packedGroup 3 0x3d7c39e8c530d364b4c77e4daf9b5e1d426f7d3e713a1498e3ab93e78eaa4f9c25387669feb1dbc7fa8f4724c61dc29f3c75127ce37bc3a780a7211e3ff46d78bad0ece484c70d8f5f1e8a425c6c48b3d0ee236dc97f876f219a40fca5a92f321be52ac768876320b24aec5ed875513124ae481294671cfa3dec94c89eb0eb6284c67692d122964f2ca158d21289d4f9e9f38daf0ece41647478c0b181240fc780874f198a1d5281fce1b1b6e40fa747ce8f257252b2747cdaf0ece3a3c7af876f0e7a3b443b192d328624ab405387550e9e0daca5e9117282a3064808870318fa46c4a075431a57236bc3b38e8f1ebe) (ReplayFast.packedGroup 2 0x24c64f9c3b3875524ba129c25284ab1c0a25646d787511b5a3b443b18e5d1ef6378ca098def1ebe35b43b84defa4c637bc3b387631bc63dec3a88dad175a1dbc45b875513121a6c5eb93cb195a170c86f92ed0eb227b47fa91051e8e2cf47e1933c9bc7498c3a88dad0ede378ca0087710eb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000000110200000000000100010002000000001100120001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000000110200000000000100010002000000001100120001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x100000000000110200000000000100010002000000001100120001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 44, 56, 60, 97, 112, 128, 177, 184, 188, 236] 0x100000000000110200000000000100010002000000001100120001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 88 ≠ false
    have hv : Q7.OrbitH7.ext p d 88 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

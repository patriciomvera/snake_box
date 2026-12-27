import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13623c4688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c51827) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf6de625a)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe05b9370)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb55632c4)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1338b6)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd7da834e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x19231444885)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1015fb260)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de))) (.fork (.fork (leaf 0xea19431845) (leaf 0xecdd2254)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xc057923a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x116e2626c)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 1 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 23 2 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 29 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023e474879)) (.fork (leaf 0x15a2744680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xda19426845)) (.fork (leaf 0x1622a453829) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xfbdf025c)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023f47c8f1)) (.fork (leaf 0x13a26c4581b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe65c5388)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xbad6e238)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x110e1a268)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdc5b124a)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x106e0640a)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229451885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf1ddc3b6)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xc6d8630a)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x11ee36270)) (leaf 0x1fa3e47a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 3 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 27 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 24 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 31 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x19a2b44688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd159b244)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x820f41081d)) (.fork (leaf 0x1ce2a453827) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xf8dea3d2)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x143856))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x10de14266)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1141fb)) (.fork (leaf 0x13a2644a815) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd9dac356)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x104e02262)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x73)) (.fork (leaf 0x1c629c528a3) (leaf 0x148860))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xefdd8256)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xc357f2fc)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11ae2e26e)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 20 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 11 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x340580a012223044010) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd5da4246)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c2d853)) (.fork (leaf 0x1d22c454829) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xfddf425e)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023e4708c1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe95cb252)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xbd5732e4)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x113e2043e)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1ae2644b887) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xde5b524c)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x10960b414)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb21240c809)) (.fork (leaf 0x16a2a452825) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf4de2258)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xca58d240)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x121e3c272)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 22 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 13 2 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 32 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15626c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122814)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x13225c0c817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf7de83ce)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12789e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b806)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10ce12266)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x10d1fb)) (.fork (leaf 0x16a25449885) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd8daa352)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1622b4548a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1035ff260)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xee5d5254)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11e88c)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x118e2a26c)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 11 5 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 23 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 29 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x12223c46889) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd4da2246)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a32c2684b)) (.fork (leaf 0x1d22a452889) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xfcdf225c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x2023f4788c1)) (.fork (leaf 0x17627c4d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0x10415f) (leaf 0xe7dc8250)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xbbd702de)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x1358ba)) (leaf 0x1fa3c4768eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13225c49817) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1da2b45288d) (leaf 0x158880))) (.fork (.fork (leaf 0x106a0b) (leaf 0x108609264)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x9211404805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf3de0258)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x120810)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15226444887) (leaf 0x11fe38270)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 25 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 31 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023e47a879)) (.fork (leaf 0x19a27446885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd259d338)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d22a4538a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xfadee25c)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10315d) (leaf 0xe55c3250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb9d6c2d6)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1348b8)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023f47d87d)) (.fork (leaf 0x16a2744a885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdb5af24a)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc708df)) (.fork (leaf 0x1d62b45582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x105e04406)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1c62ac51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf0dda3b2)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x138840)) (leaf 0x1e23b468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 15 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 2 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1a626c4b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124818)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d638c35863)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b434851) (leaf 0xffdf825e)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x42004)) (.fork (leaf 0x13a2544681d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xeb5cf252)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xbe57523a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x114e22442)) (leaf 0x1fa3c4768ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1ae2644b817) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdf5b736c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb3d60234)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x10a60d418)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12223c0880f)) (.fork (leaf 0x1ca2d452885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf5de4258)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x13a844)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 22 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 28 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 25 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19623c4688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xced96242)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1322540c815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xf75e73cc)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1b22644b895) (leaf 0x142854))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe0dba372)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb65652c8)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x10c611266)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x13a25449885) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd85a9350)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1d232454889)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1025fd260)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x60040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xed5d3254)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xc157b2f4)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x117e2826c)) (leaf 0x1fa3b46686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 11 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 29 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f23a46c879)) (.fork (leaf 0x10e18d) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd45a1246)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xe21a428849)) (.fork (leaf 0x15229c44829) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xfc5f125c)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1762744d81b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xe6dc638a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xbb56f2dc)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x111e1c268)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023f47687d)) (.fork (leaf 0x13225c49887) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdcdb224a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x119882)) (.fork (leaf 0x1da2b45588d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10760740c)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x10a20c02803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12c828)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x11f637270)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 10 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 21 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 3 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 27 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 31 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f23dc74879)) (.fork (leaf 0x19a2b44888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x15229c14827)) (.fork (leaf 0x10d1a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12e82c)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8d6a2d2)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x10e615266)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1181fb)) (.fork (leaf 0x13225442815) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12589a)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1d62b45588b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x108175) (leaf 0x105603404)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7c078)) (.fork (leaf 0x1c62cc538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf05d93b0)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11be3026e)) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 7 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 24 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 18 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 30 6 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1a626c4a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd65a5246)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1ca38c32863)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xfedf625e)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x4004047f0f81e038060080)) (.fork (leaf 0x11719b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xea5cd252)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x114621440)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xdedb636a)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11a804)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21d434859) (leaf 0x109e0c416)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf55e3258)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x15226448889) (leaf 0x122e3e272)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 22 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(low h 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 13 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 32 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1962ac4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xd0599244)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a453887) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xf85e93d0)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7567236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x10d613266)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10f1fb)) (.fork (leaf 0x16a2744c895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd95ab354)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x15a2ac5182b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x131832)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6604c)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12b826)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xc257d23c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x1378be)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 11 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 5 2 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1a224447889) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd55a3246)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12f82e)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x2023e4788e1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1298a2)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbc5712e0)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x11361f43c)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12681c)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x108e0a412)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x9a11406805)) (.fork (leaf 0x16a2a452885) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf45e1258)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc958b240)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x139842)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 25 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f23d474879)) (.fork (leaf 0x15a2344280d) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xfb5ef25c)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762744d88b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4386)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11c808)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x104a07) (leaf 0x10fe18268)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13a25442815) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdbdb024a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x2023f47c8f5)) (.fork (leaf 0x1131ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x106605408)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf15db3b4)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xc5d84306)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x11de34270)) (leaf 0x400788ee1d83a0680b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 27 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 24 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 6 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 31 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd75a7248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xe21a428831) (leaf 0x130830)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12a8a4)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xbf57723a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x115623444)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdfdb836e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb45612c0)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x10ae0e41a)) (leaf 0x1d239c648a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15e23c1780f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xccd92242)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x19226444809) (leaf 0x124e42274)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 28 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 8 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c4688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xce595242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf75e725a)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x13225c4a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe0dba24c)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb5d642c6)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x10be10266)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2644a893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd85a9248)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x13a25446885)) (.fork (leaf 0x1762bc568ab) (leaf 0x154878))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x101dfc260)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x5d03a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xecdd23a2)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x11762726c)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 1 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 26 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 23 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 29 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023e46c879)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x19231c24847)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xfbdf03de)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023f47c8e1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xe6dc6250)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xbb56f238)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x11161b268)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x2023f47a87d)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdc5b1360)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x119802)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x107607262)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf25dd3b8)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xc758730c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x11ee3646a)) (leaf 0x1fa3e47a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 27 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 18 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(prev h 31 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f23dc748d9)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b494))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd1d9c244)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c628c31823)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xf95eb3d4)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb85692d0)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x10de14426)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1161fb)) (.fork (leaf 0x16a2644a885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12581a)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x105603262)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf3)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xf05d9256)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xc3d8023c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11b62f26e)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 20 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1a625c4a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213424811) (leaf 0xd5da4346)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1d22a444829) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xfe5f525e)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023c4708c1)) (.fork (leaf 0x11519b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xe9dcc252)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x11462126a)) (leaf 0x1fa3c4768e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x13225c43817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xdedb624c)) (leaf 0x1a232444849))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb355f2bc)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x109e0c264)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b452885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf4de23c2)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x105147) (leaf 0xcad8e240)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15222442809) (leaf 0x12263d272)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 10 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 22 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 25 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 19 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 2 (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19626c4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x122894)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x16e25c1b817)) (.fork (leaf 0x16e2a453827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf85e925a)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe1dbc24e)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b886)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x10ce12422)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x10ea1b)) (.fork (leaf 0x13a2644a885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd95ab248)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x15a2ac5188b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x103e00260)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x64048)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xeedd63aa)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xc1d7c23c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x13783e)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 2 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a22444788d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd4da2342)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe21b42884d)) (.fork (leaf 0x1d22a452829) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfcdf23e2)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023f4708c1)) (.fork (leaf 0x17626c4981b) (leaf 0x1458da))) (.fork (.fork (leaf 0x10615f) (leaf 0x129822)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbc571238)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x11361f26a)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdd5b3364)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xb155b2b4)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x158900))) (.fork (.fork (leaf 0x10a177) (leaf 0x108e0a264)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x11221404805)) (.fork (leaf 0x15a2a452825) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf3de03be)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x120890)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19226444887) (leaf 0x11fe3846e)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 10 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 21 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 3 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(prev h 31 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f23d4748d9)) (.fork (leaf 0x19a2b446885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd2d9e244)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x820fc1e83b)) (.fork (leaf 0x15229c52829) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xfadee3da)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x13a26c4981b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xba56d2d8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x10f617268)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1aa2744a885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdb5af35c)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e4788e9)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x188709610))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x106605262)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c62cc51883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf15db256)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xc4d82302)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1388c0)) (leaf 0x1e23a468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 21 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 2 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x124898)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xf21d434865)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21b434831) (leaf 0x1005f925e)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x4c018)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12a824)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xbed7623a)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x11562326a)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3ec778df)) (.fork (leaf 0x16e25c49817) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4561234)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x10ae0e264)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf5de43c6)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13a8c4)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 22 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 25 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcf597242)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2a453887) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf7de825a)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12781e)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb6d662ca)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x10c611420)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2744a893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd8daa248)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2b45582b) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x102dfe260)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x43)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xeddd4254)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11e80c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x11862926c)) (leaf 0x1fa3b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 26 3 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 23 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 29 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x11718d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xd45a1340)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf21a42c849)) (.fork (leaf 0x1d22a453829) (leaf 0x151872))) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0xfc5f13e0)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023f4788e1)) (.fork (leaf 0x1b62744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe75c7250)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xbbd70238)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13583a)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1fa3d47687d)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb2362)) (leaf 0x19231c44849))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb0559232)) (.fork (leaf 0x1da2c45688d) (leaf 0x18c711620))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x132834)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3205404805)) (.fork (leaf 0x15a2a452885) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf35df258)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xc8589310)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x11f63746c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 10 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 19 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(prev h 31 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23dc6c879)) (.fork (leaf 0x15a27446885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd259d244)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xe21a418829)) (.fork (leaf 0x15229c52889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xfa5ed25c)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xb956b2d4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x10e615428)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdadae24a)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023e4708d9)) (.fork (leaf 0x15a2ac4582b) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x105e04262)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x7f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf0dda256)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xc458123c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11c63126e)) (leaf 0x1e23b474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c33863)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xff5f725e)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x10e201)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xeadce252)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11d88a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x114e2226a)) (leaf 0x1fa3c4768cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16e2644b817) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a884)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x10a60d264)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf55e33c4)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xcbd90240)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x12363f272)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(bitC h 63 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 25 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 32 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd0d9a244)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229c43827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf8dea25a)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe2dbe24e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x10d613424)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd9dac248)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1318b2)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x70060)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12b8a6)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x11a62d26e)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1a22c44888f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd55a3344)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622a444829) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x12f8ae)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe8dca252)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0x113e2026a)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2644b887) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12689c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb255d2b8)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x10960b264)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x11e21c07807)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf45e13c0)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xc9d8c240)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x15226444885) (leaf 0x12163b272)) (leaf 0x1fa3d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 25 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 32 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23d46c879)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x123816)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xa213424845)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xfb5ef3dc)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023fc708c1)) (.fork (leaf 0x1b62744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11c888)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x110619268)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdbdb035e)) (leaf 0x1b2324638c5))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1622b45588d) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x106e06262)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf1ddc256)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xc6585308)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x11e635270)) (leaf 0x1fa3e47a8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 31 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd7da8248)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x15229444885)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x1308b0)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x5a034)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e))) (.fork (.fork (leaf 0xda19431825) (leaf 0xec5d1254)) (leaf 0x1181d1))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xbfd7823a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x1368bc)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe05b924c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4d622c2)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x133836)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e23c2780f)) (.fork (leaf 0x15229c51887) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12d8aa)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xcd593242)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x125643274)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 39 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 1 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x284c50a8a09141628044f889e1139e271c4e480e7096e22f26c3cf511e8a3c5c7a48f4d1b223d0c7a38d871e96285c4d38a31137a29344e88a2d13c6284c4f98a029ea33d447a18a049ea33d446c889f49ea33d347a889e49e9b3d247a689d49e933d2478b89be9e933d147a489ac9e8b3d3c7a289909e9f262478a898a9e9728ec7a58a389ea73d4c7a18d911ea23d3478b8f49149e294451c8a3b1e8e28c46c38a17140a27d44f289d5137e26ac7a5c99d11e6267a6c3ca3b147228244828a0a9e8f28ec51c8a1f121228827a9cf531e9a3d447a18d911e2e3d1451a8a37143e28847a389bf13aa27944fa8a05142e28645048a0b140627cc4f189d1137a361c4c889a7133a267c05384831175361e4c48d8713153d1e7a48f45135626b44cf89911c92262a7a9cf531e8636447a88f4d1e2e3d247a28f41143628745048a0513ea27944e989d5138e26fc4d589ad133a264c00f897512f53d3678b8f4d13813c5e4da8f17136d3d4e7a18f53140d3d0e4fc8f2113f53d4e6c88f5313ed36464f48f1913d53d4e7a88f5313cd3d467a88f4d13ae27644e389c1136a36444db4f539ea63d444ed4f539ea63d0c4e24f539ea63d1c4d94f539ea63d2c4cd4f539ea63d3c4c34f539af635e44b94f519e863d344e14f439e8e3d0c4d84f479e963d1c4cc4f4b9e9e3d2c4c24f4f9af235dc4b84f4d9e863d244d74f439e8e3d0c4cb4f479e963d1c4c14f4b9aee35d44b74f499e863d144ca4f439e8e3d0c4c04f479aea35cc4b64f459e863d044bf4f439ae635c44b54f419ae235bc4b44f3b9e7634b279fcf3b1a553cf66948f3b91a2349a798cf3117ed3ce67988bf49e6f3cc45f94f359e622fc2799cbef1e63231c5f64f2f801224e40054f2d801224dc0054f2b801224d40054f29800a24c40034f27800a24bc0034f25800a24b40034f238012244c0054f21800a240c0034f1f800223fc0014f1d800223f40014f1b800223ec0014f19800223e40014f17800223d40014f15800223bc0014f1391a623244714f1191a2231c4704f0f9192234c46f4f0d918e234446e4f0b8f4a002a784c7a300153c1e3d0800a9e0b1e7c0054f038f3a002a780c79b00153bfe3cc800a9dfb1e5c0054efb8f2a002a77cc77300153bde3b8800a9deb1dbc0054ef38eda002a778c76b00153bbe3b4800a9ddb1d9c0054eeb8eca002a774c76300153b9e3b0800a9dcb1d740054ee38eb6002a770c75900153b7e3ab800a9dbb1d540054edb80161d4c0044ed980161d440044ed780161d3c0044ed580161d340044ed380161d2c0044ed180161d240044ecf8e32001a766c717000d3b2e38a80069d931c4c0034ec78e22001a762c70f000d3b0e37380069d831b940034ebf8dc6001a75ec6e1000d3aee36f80069d731b740034eb78db6001a75ac6d9000d3ace36b80069d631b4c0034eaf8da2001a756c6cf000d3aae36680069d53001c36580049d4f001c36480049d4b001c36380049d47001c36280049d43001c36180049d3f001c36080049d3b1a940014e9b8d46000a74cc6a100053a5e2c180029d2b16040014e938afe000a748c57d00053a3e2bd80029d1b15e40014e8b8aee000a744c4db00153a1e26c800a9d0b135c0054e8389aa002a740c4d3001539fe268800a9cfb133c0014e7b899a000a73cc4cb000539de26480029ceb131c0014e73887e001a738c43d000d39be21d80069cdb10e40034e6b886e001a734c435000d399e21980069ccb10bc0014e63885a000a730c42b0005397e21480029cbb10340014e5b8816000a72cc4090005395e20380029cab10140014e538806000a728c4010005393e1f280029c9b0f8c0014e4b87c2000a724c3df0005391e18080089c8b0bfc0044e4385fa0022720c2fb001138fe17c80089c7b0bdc0044e3b85ea002271cc2f3001138de17880089c6b0b4c0044e3385a20022718c2cf001138be16680089c5b0b2c0044e2b85920022714c2c70011389e16180089c4b0b040044e23857e0022710c2bd0011387e15d80089c3b0ae40044e1b80120adc0054e1980120ad40054e1780120acc0054e1580120ac40054e1380120abc0054e11850e0012707c2850009383614180049c170a040024e0984fe0012703c27d0009381613d80049c0709e40024e0184ee00126ffc261000937f612f80049bf709740024df984b600126fbc259000937d612b80049be709540024df184a600126f7c24f000937b612680049bd7092c0024de9849200126f3c247000937960028245000d378e0028243000d37860028241000d377e002823f000d3776002823d000d376e11580009bb308a40004dd7844e00026eac2250001374e11180009ba308840004dcf843e00026e6c21d0001372e10d80009b93056c0004dc782b200026e2c1570001370e0aa80009b8304840044dbf823e00226dec11d001136ee08d80089b7304640044db7822e00226dac115001136ce08980089b6304440044daf820600026d6c101000136ae07f80009b5301ec0024da780f200126d2c0770009368e03a80049b4301cc0024d9f80e200126cec06f0001366e02f80009b3301740004d9780b600026cac0590001364e02b80009b2301540004d8f80a600026c6c0510001362e02780009b1300dc0004d87806a00026c2c0330001360e01880009b0300bc0004d7f805a) (ReplayFast.packedGroup 6 0xd1a864c7bb0b1e15aa863c123024a420a862c8cf0d521c943a25021918240842ec50c38f6215442b650c191aa1f844518826a17f116427685b6a17b1c3485dc273119542e60ba88c0a16f140c2c2853ca16b1e143bd852d1e2615ac77f8572a16722e447690b1804a22e2857c7e120993e5646688cb0c7e3e52850d0a1192d42b68508c94a13f427c67850aba13e33ca854d0a11931429e8508c9aa14b427c67a50a3917a128c25f50a199223c9c649509f99da3cb4677509d9182068c0ba509ba0fe3c3c2cd85b6a08f1544823508d9182068c8465099834623040d1819f0352230c2cb85d6a0b341646575097a0b232b284ad0591961424e82c8cb2a12334541928d16a11f180c30286071182235c846c35b02e9422e1a083451c3a420a844c8bd097612fc7588e691e1d421e79582c4a10b22f425384bea1070c7418c8f10a10317ec461507f888e117c787507d82f6230283dcf25069a094283cc56b0ae63bfc823507783fe232a83ac8d707a238f418e8f10a0e7129407088c2a0e312fc45e50698f1e1e4c83488caa0df18cc462506d8692245c1a25017917e16d441688271d0a1ff480b506b918a22c431950698462419e0fe88caa0cb1abc39e50638ad615cc77f87c11e25418646581fb124a07fa82fc26b04ca3c327efcfdf104e3ba43bf8f12a0bb235c6f88df307a93dd646a88a51ee9416e2858135118141666548f291955415e270853ea0ab1fbc45f505385c60b1271ec3d11c7a0f52828c82d11a9413e188820ea09b1f0c434504b8e563c3a749c8d7111e22347498e9d11b5412644688d6a08f15247895045917e410e2cb85b4a08320ac4af8826a07f165c2da503d80ce018446c4fe991ae2224763888ea03b067c0ce81a1203a3fa281cce2f1e21408e37d86f11e1d40c602283f31171407646788d7112a1f8446087f7203a1e14418501d91ae1f8446087f70dda40742cd85d709de40c27f4c1a1033a067c46b88950fc223043fb8fe9204620cc4478efb10e53fa646b88c10fee3fa444a87e120723c4c419888f1df621ca81cc8d7112a1f8446087f71062142481c85d90b36233c80ec8d7112a1bdc80e503b8f8a0c54466503991ae230475c8eb30ba63bcc44450379c7639041a3503592560c3c7b28342a0670d1c4958342a063399c2dc502f9d7e40b67338f0ea05723042ec85d30b3640a675f8f0ea04f058c272853ca04b1c7c78750239fd21dec78950219fd2407e2848f12a03b3c3c38f901b906a223280cc77b202f1e147895015833a06b47c850138a9615547895011838a246c0e1500f919e1c7c3a1500d8d72233a805c8010ff223041b288d6a0131abc466500785ce0ba4802c3f90a69400e20f88cca00313d42718f129fff1cfc4674ffd89d213747894ffb8722211446b4ff9918620fc25785fa9fef1c1c38286ff017e012c4654ff59176119c221848e9fe70f5c46b4ff19e5a3c427f7c54d09c615c27f6c45309113fae1ea88d69fd3230427e85990bb13f9e45f84ed08a616ba7f2c63311893f8e31988c49fc322b44674fdf91aa20b44ad882a9fbb08044654fdb918a057c0e54fd99ada35f26c3cd8718d53f5e6c38c689fab361c6334fd39b0e31927e8cd8718c53c7678e8b3a9f9f3c7459c4fcd9e3a2cda7e5cf1d16693f2678e8b329f8f3c745984f539ea62b2a7accf59156d3f167ac8ab49f873d645594fc19eb22ac27dfcf59155d3d567aa8a929f7b3d545484fbb9eaa2a3a7dccf5515193ede7aa8a8a9ea33d445404fb59ea229fa7a6cf4d14c53ece7a68a609e933d245154fb19e9228a27b1cf63141d3ebe7b18a0c9e873d0c4ff4fad9e8627f26c8cd9113dd3eae6c889ec9e8b3d144ef4f5d9eba27327d4cf5d13953c5e78b89ba9f4f3c5c4dc4f4f9e9e263a7d2cf4f13193d067a0897c9f473d044bd4fa19ade259a7cfc8d3108d3e7646486489f3723441b34f9991a20d4a7cbc8c703e13e5646381e29f271cf44674f918c6e23127c7c5c502f13e361f783fb1f1700ac45c4f898b2e3e147c3c35b11813e162cb85a31f0705e44604f81917e3dfe27285ae9efb06740bc4f7b8fc220ba7bcc6b5119d3dde27d85051e253dd63f088269ee7230c251883f0bed3dc629d8f6f8a0214447894f6d8e561ba27b5c8cb0d621aec4668f6983a207da7b3c83710d93d9618d831f1e21361e62f8f1f18c13c765968f1d165d3d467a68a671ea2361a7afc09d013e230478684811e4a3c3a7a6cf491e9a3d7a7a8cf4d1ea228ca7a4cf631e9228427a6cf491e9a28527b1ca0914163d867b088bd08a2117445d808b11713d8604780871172115445d4f5f945e291c5248f4714513d267a48f4314013d267a48d9113e13d267a28f4913c13d167ae8f45139d3d764e389c91eb73d6c21088bc9eb701b420e88b89ea73d647a98ab89eb32aac7918aac9ea73d4c54b8aa89ea73d547a98a949eab2a1c78d8a889ea73d4c7a68f5115062a145368a6f1eaa284c5198d8714ca3d5e529890f14a9361e6c38a4a9eab29bc5368a09120e282a7a8cf4d1ea228627a6cf4d1e86280a7a6cf4d1b2227ca7a6cf491e9a278a7a9cf451ea53d267a28f4913a13d167a28f1713793d167a28f4f1e82269c4d4899d133e263c4bd897511d625da7a9cf531e923d347a88f431b2229ac6c38a4b14d2295452989d113c627cc5018a191466)) (q (ReplayFast.packedGroup 6 0x489438288cea48f0fd41f488daa48b1fdc46b5243a19a22fa920cef31e253df67be88c0a473489491c8231119a233c451893d117e1f843e18872a47f233c3a0923d897612fc764907ea4771e2c3c98340a31706740d088d711821fdc4464e438a6a14fc3bd921b9d023c4a91cd225074e24f41d483ab117e1f8486688b9247222ec90d88cf05d61e4c16b82df05ca228c7bd887309ca1f0c3df87af231e390c7888f231e2644bc3fe8ef711ae230429e81a32315486e467804304e6228c37f887321fa1f0c90d52398e0a233a91bc8bf0b36110c2db5235a03e14fa919c7eb0b5d48c62519080a45f1c7c3a0522d917e13942db522b8b3216da914cf051e25489e46b838f11853dfe7bf88bea44b0e9446a827105ca0df2911ce6b210148867368e6f2101487e27384170ad548762cb85b6a2af1ac48ab921b83a2233290cc49909463c3a90bc1a50c46230290ac8d505de0df2909c89710d94846101820711b1483e7028e1101f148367008e0b01f1482e45f90450a7a1fac80f52098e5641fa7dac5b7117d3d460cd90e29f47122c45d4f41914e233a7aec5490ae13c5e06b8f0c9eab407c2ec4f4b9e96290a7a9cf531eb33d647aa8a97154d3d2e7a58f471f6229127a5cf4b1e9e268c78b8f5d1e8a36447a18f631e8e28927a7cf4f1e823e844b289631f4625d447289769eab3d547a88fb314aa294c7da8a6d121e29ba903cb3f0b1a2cf2902d2051186481c4628bcd03422f2a902d20511ae2f343108bcaa40f2f348ba8bcaa40b2f348b98bcaa40732147928c86a403338c7958ce4a3ff33e48d98cf6a3fb34047978d02a3f335346a791f923f7210446151f99a9e45146a651cf9a5e415469851c19a7234ec8e0913da27a235a8e0d1c1239e23528fbcf1121060b641a14e4da1063fca72bce571c9a236a8fac3f109da14d28f9cd8b1afe23628f8c587230547be5fc863f17f547b66038c090cb6193c46d51eb8052004c00688d8a3d30fb446d51e5812e026446c50dda1ba47928f3c4e50a6947962c388c4a3c7139480351e18bae23028efc8c30956168484051dd8b7623028edc1c71189476645e8f5b0836445404188b8a3af161c89451c39186180c8e15147917601048998df9228d47567948f0ea3a70e141ad91aaa3a316740b488c0a39f34e41ae8d3aa39b16dc45f51cb9ac635928e4c35b070947160ca91c4a38f065c8e2c5511185470e2cb9080a38334e48058d3aa37f064446151bd891a22ea8ddca1f08ee28828dcc3451c520d028dbcacd0a162b3a8dac50711b546ce17482ed11aa1e4446551b1919a1a6c4a88698a35f236c28383e90a7d46b606d88d8a357235c89e91a69fbb07e44748fdca3533c5c7ae51a7911e235a8d2cbf90c8e2fea8d1cc07181207a40f788d8a34337d4898519f88ce11d4787519d9122235a8cdc8bf0c6e177c2db519991ae222c4a68890a32f1a6c46651959116235a8b8c48b117545d68ba9170a327139c1f88534a3231ad439e518f919a084c4768218a31b22fc3f09152a0070c4418990030ad5462e0b18587039546262c9858f0395433627690cca30f22ec8a3809b0181461646786ab0e5a1d028c1c3f90f1e14d2803c2e5200e232a8c0c0cd01a63c328bfc8c3031a369c0c8517d825a049c7885147917644cc8858901228d45ee466832f21063894107517986b60dfa8bbc1690b6d45d60d68607118545ce0d481af118a45c630788c0a2df22ec049807f019145b6326865321e145ae37986fd1e1d45a645487b910d1459e06e90731e19459646787411d661cf28b1c1e506560d526c7c8cd041e363c10c5161825204ac46c515f842e2484109513da27a2024460515d917a01ac079515b918205a40bc51598f563c4a8abc6b10d76455610788cc9c6b22e401390671b7a38d478851539efe22fa8a8c13d1e21453e26188bca29b09b4786514b91aa026c0498f0d069a09b41c150538696076482950cfa19e23028a4c07f228f0224786514590720e6c46b5143842223328a0d13d06b644fe41788d4a27b402c1b188d4a27703ec45e5139892222ea6f3cde7224544de46091310b4605a44615135904e2352899c8bb0182239c062513182ee2302897c8d50fe63dea896c38312760dfa895c37f11a944a6272856aa24f165c2ce9125831e230a891c8cd03ba083a890c6b11199447e0e8820ea23b235c0d1835b1fd5446e37a86eb1e1d446645e84c1128612fa88bc8d50f12209a88ac0f11179444e46687ad1e0e1a72888c08500fa3c32887ced91da20c9487a88d6a21b23042cb861b0bb1442e05f88baa21340c405f5107834606740d288d7118620dc4474f7b9ef62352882c8d7106e181444c888ea207231405681c8a20323140ae81caa1ff09bc13a88cf11961ad433b50fd83ee232a87dc8bd21d6236c25e8e590ad943e63e587c91e2543de39e88cea1eb1f3c3e88f12a1e7185428185dca1e3125424e88daa1df22f483f8f0f0932130280fc4fd203d43b673b872511b543ae207841311b543a620f90e78f8615aa872c6b50d720d02871c8c51166163c31950e1919e1cf44ac8744a1bf3d842db50dd82c6161c0e150db832e067c0e450d984620d0286bc8c1035e42e2813c15f204d435646184b70abe17da869c8c11186165c81085510bf943460d4819f2102433e2cb88c2a19b11642d750cba106) (ReplayFast.packedGroup 6 0x2c647e44fab9f56481a8ffcb1b1f573eac5805299960a3eae7d58ae6a4e32bac7d5cfab15a147f656a8fab9f562afa94bcfab15853f165528fc4a4df2a8c7e24fc395423f0a7e0ca9f1f85473e8e78fc09f7f2a6c7e04fab9f563efa8e7cfab15393ef653e8fbca52b29ec7de4fbb94f23eea7dcca771f75499e9338fb89f6f29cc7dc4fab9f563eda933ca751f573eac52b4f4b9f56296a7a4cf491e953ec67d88f4a9f573eac51e51c194823eae7d58a22a3533eac5134f4f9e9e46a2959d2b323513f666b48fd8a52735ac7ec4fa592c63e92932c9651f493cee79d92649e7f3cfc9494f3d9e7a470279dcf3b24cd3cfe79f92949e7b3cf48e75273a4e649ba94dd29b252d480690091fca4e749cc938529ba5364a62900d20123fd49ce93990a4a5374a6c8555201a402427a939cce124e54a6e66f929aa40333749005279a4f249d293dd27b24ed480e901929ea5434a8494e5279a4f2424a93dd27b2129480e9019058a5434a8484b5279a4f2329a93dd27b1949480e9018ca2a5434a846505279a4f2429a93dd27b2151480e90190a0a5434a848565279990649e293dcc8124f5480e63f9202a54331f49505281a50249aa941d28324f94a16942927ea54b4a9495152a7a54e4812954cb8325513c7678e926c9f9f3f3c9464fcd9f9a4a3a7e5cfcb255d3f267e492b0a40f481c58b8fc69f7f2a647df4fb794e23eda7a2cf451ec53eae7d58fae9e8b3d147a14fab9f563eb27a2cf451b213eae7d589dd1f5226847d34fa59f4a3e844bc51fba28a47ea9c0d24f11954dfe1fc83ff1ec2442a9becd671ad23f6280bd01711a94dee31c9318a3a7474c46a523fa47e22f28bdc33522f5466e8cd88c4a137426c45f50578096415a85ac52921693f7e7ef88d4a5a30fe496851d9883e476292cc44d24b1462e0cf918aa49b0fe492650539e56414a866d0cd117d4de60b19128a17f42fc45f53778c66231281fd03f117d3dae35a8f6aa6eb3d6c2114f6d9e4e3db272bce8f1cad4dce1be88d4a41b483445e520fa41e22f28afd15f119944b689688d4a1b7436c46250b3a1663e2a71ece3d11ad4dc67978302a6df064c461536d831a230a9b5c18911854da61e888d6a6cf17fc46153658c6a23129b1c5f711854d862fc88c2a6bf0854466535d86fa23529adc88911ad4d6644388d6a6af130445e5355804e22e29a9c02311714d462e988c0a69f20a446a534d8bfa230a9a5c5db11814d262ec88c0a68f175446053458b6a22fa9a1c5b3117d4d0625e88bca67f1d14467533d8e82233a99dc747119d4ce63a188ce9f37402c7cd53379e3e1a9a99acf290e354cce34c88cca6633cbc3d34f5f812a3d7a997cf2d0ee94cb679386e8a65719e446553299e2a0f9a78dcf1b02094c9e1e988d6a64b062c461532387b2235a990c67b11954c7e795875ea63b031445d531b838a231298cc1cb11894c5e1c388d4a62b0e0446a5313870a2352820d04111a94c4641588d4a61f070c462530d83922312985c4bf11794c2625d88bca60f03d445e5305818222ea981c0c711754c0606188baa5ff032445d52fd891222ea97dc5b1117d4be62d788bea5ef03dc45e52f581f222f2979c21311993c967928250a5e3086446652ef842e2332976c0f311794bae39e88cea5d3123c45d52e7805222e2972c02111713c6678c8430a5c719dc46552e18cea232a95ecf0525794b7e26088bca5bb230c7408e830bf94b6e34b88cca5b3010c05f52d78d6a1f727fdd1451ff6230a96ac8a30fc221a2969c7870efa3c4a968c8bb20620fc48b788b8a59f024c04d8f0ca59b3c9436a52cb919609bc964c23100863da2963c19d0346230c41b88d6a58b3804703918ea587235446b835b1fe60ccc1c252c1833a068c4618f6711ad4afe46a835b24a54af6779921aa27b407c29e500ba01644f295dc8bf089a3e0295cc7e3114621a295bc8a710d14ad62cb91369e9f3d3c4d252b39e9e268a903d20716814ac69038b42a55f481c5a252ad97322e72955cb99173d4aa65cc8b9aa54f2efc5e052a5977e2f0a902d205179d4a8e9028bd0a407480c64552a1a406322294fccb519714a7665a8cb6a4034804673529ba40233a28ffd1ff19f54a668ff8cfca3fb47f46825297a3fa341a8e7d1cf1a654a568e78d34a383470469e5293a38234fa8fcd1f91aa14a468fc8d52a51f481c5a3528da40e2d22945cb9917414a265cc8ba2a50f2e645d25285977e2f12941cbbf178d4a065df8bc8a4ff48145e9527da40a2f5293dd203191949e69018c8ea4ef32d465d5275996a32f2939d20119d549c68ff8cfea4df47f4684526da40e2d2a935d20517ad49a68fc8d549eb33d645645267a39e34da932d1c11a813d4e7a98ae2a4c7163c2c88340a4c315642a68f12a4bf22ec6ff8df30189402e1ae900b11a9415e021804d20ae22e292ed181031d496e92789552366390a92cc8bb1ec2116488580411171495e4678953223648be4678897245d495627688b8a4a70e0c46a52518216233c38088baa49f1c0c467524d91760fc41ff88b92497020c8854e4386fa2352924c78b2473165429a5225a44a24f446788a3117e1f8491c88729cd722fc2da8e6b0b5d48e691c88bd249222ec91288bf09ca1f84467810b07520eac3df87af0b5e3d8445d8273222a3fdc8858f5b009a43747218572a493))) (q (q (ReplayFast.packedGroup 6 0x511e3d787bf1e2551168239360a8871e3c4655217a42e235aa20c48123aa3c32a1fcc35041230caa1ec44508b63c3aa1dc8351066407c9a493511cde3ae4787543791ae1264a1b9218a87350dc78750299d9240a2a1bd0250fea4122a1ad031133d50ce46794010dda3c3a6e5d14322aa366c6e588d8a863026404b9211259d50be963886ea85b235ca15c19f118550a646786ff2321509e041925525f1509645d931d11e24bfaa11c8bf117a1bdc3768f0f20fe4d0ca10ce7326ad507e253849b1e1d507629e893f0a6d506e7e48b56a8334d447379348a82f2fe40e98bfaa82b22fc2cc84df2689504e7648f0ea36b140c8da5411a3664ebc91d540f8a06141c878540d91ae23044618837209240942d2922123c1502e7c2915b1185502622688bca80f08e487b5405839e3c92a01c705119d3f767ee88caa803233c8129338a7ff22f420b844b26114ff646786ad25d54fee467902526714fe605d83fb25f94fde46b917326d14fd646786af1f254fce57f926115f94fc6465823121f94fbe1cf8346a7db07047f153eb919e1ac47c953e9969a47445a753e788c611b478753db986a30cc9ed867d11b54f96567812f15994f361a893cca04b1c9c81253e3814602847865151a0b645429f0cf2321e94f1e2b88f5d278d4f7e46a87e50f0a44d278cc4150d663c629eeca5501aa294a9edcc350d0630ca88fd11f119940a67369028a7b345f485c53d78fee47829ead19f0ffe47829e9c7b10aa215ba9e8cdbb20714f3e16a82dd1e214ef63c690049b23345c87a8d14a3ff4b4c80250e78836439a93acf130b3e15249a64f63a26a3ba482851cf8f8621ca7a7d2971e9e3ee47e08ac5239e3f0c57693851f923d8c9378ac715b62bcc7ac8fbd15c22bd478e8b0f21563d0c93a8b0b214a2d845ae91ff16ee2dcc5b790a925124a2c9d2926b214e425c9538d91215a428479a8c0318022ffc60a8c11181a30ac6138c23240a310c61f93bca10f077c84353cd83aa3c929e5c1d9210d4f263fe8f12a78f154478953c59b26003c46c53c388ca3c3a9e0cc350d0230ca9dfcc1718263e9c6158c27188230f49ded2a324fe31dc63a8fa12542335c94653bb86c244aa913c6030c1a489a9dcc38b0726235c30288c2a76f011c45c53b58102023478653b386c2494a98ac26726294ec6138870711a94ebe87293ad8476232a9d5c8bb07f245c27e8cfd118e14ea66108c3aa74f308461b52ab97fa302a799cbfd181d3eae7d58f32a0b341647995277a4ee4aaa9d2cb6b25554aa693b92a8a7472dac9545207a40e2d4a8ffd1ff16b149c69388b02a7432ba45814f45a4e22c229c2cae916113efe5608ad29f872b0456c4fb79f6e3f0a933d2671f7d47f67db8fbe9f573eac94fd29f24ef49dc93ad27523ff47fc94cd29924e349c494bd29723f948fe8b2923ea52f4a5c8e7d1cf24cf3d2c9334f4f9e9e4e12959d2b31e894e0e95993829e934acc7a4539fa5664e127d5d2b31f554a7e959929ea4ef4acc93b5275a56649d28ffd2b323fd4a669599298a4e34acc93851fda56647f294bd2b3252d473e95991cea4cf4acc93351a9a56646a28e0d2b323813d2e9598f4aa70f4acc9c34fb1a5663ec29cec62b10a94e6e31586bea7331cdc25953978fa6192a9cac7d30ab94e4e427884ca7230ab40fa538f86d207ca9c6c39d05314e2e4258848a713212c3134f4d909614527a4cf491e994e167a48a5ca70f3d249c34fb19f624e129c1cfb1270546a68d48a58a383470452c4f459e8a29629c3d1a914bd4e168e08a5ea7073d1452f4f4b9e8a3d2a934d2691abd3f1e9348d5c9e77347479d5273a4e6344a946d28d1a2549e693c8fc69f4349e4666526da4da33326c3cc471b0d481662392049f4f31149024fa9983630ba6c8cc19185d4a0660d8c309e633cc4602526ba4d63012943d2872501425684a9280a1534a1c8544fada12a42a27a1cb6516f53ebe5b18b7aa52b2d8c5be4f1d96263c7284fcb13213d3d4e7a98afa9f7b3d4c57c4fb39f663ef27a6cf4d25293d8e7d99294a35346a451f4f459e8a28fa8e0cf4523814abe6b08d649f4b25dc7d2526592ee499294dd29b1a2148069008d0ea4f749ec9574fc7a4f6333a950d27b1991480e90192a0a563480c66252afa406332a950d2a1198d4a3e9508cc29e8b3d145124f499e8a3d228d4cf45235149a66a59268a523352494851f99a8e47e279dcd251e753cfe6918f3e9e7b348479e527399b649ca946ccd924e549e663d9278a4db31e493c4d8798ba361a902cc5b1b0d3f5e62c8fd6a547315c7eb4fd598aa3f5293fcc531fa93f4e6288fd2a4fb313c7e94fd1989a3f42798cbeb1e6149ae5f48f309e732f9c79c50ad97ca3ce279bcbe31e6d42865f08f369e6b2f7c79a4f3397ba3cca940cbbd250142a65dd9280a5072ee494150a7976e4a0a942cbb52509425e5d99284a54b2ec495252a7975e4a927d5cfab254d41665d592a69f573eac5d65287972e4a1a84acb95250d4a265c99288a1272e44944528b971e4a2a94ecb8d25154aae5c592aaa55b2e24955529fa53e4ab2954cb8525593eae7d592a8a53f2e1c7d5cfab16d149de5b68fab9f562d4293acfab16a93c765948f1ca13f2cac78e4fcf964e3f3a855cb251f9d3f365918fcca14b2c847e64fcb963e3f2a7e4cb1d1f9547fe8ff8fc8a40f) (ReplayFast.packedGroup 6 0x496c88e87350e561c8c83f93091eee52a292dc8bf09ca22f4467895326721aac38f87310e4e41fc9848f77295352a429e54ff8cd24a4e335853a9eef1efc3d78f7721d613fc2869446a86b231445d947b291a53dc755931902c61ee458a94e30f8e342c3df87af292e347c3e18c4b119a22f44678cd1152e50d45728a6d25262f6c51d8d5725d64cf48b282750dfe1bd4a1e8c9d1a8a22e4a6d94fd0aca103c2b4841315fe2af445f8b6729fe539c82a88c124b6390c96192bf06660b94a2d91df245e495c9578d15183a41fc8778fc709822ea479d90291ce2126c510926514a63d3c60491ed0cca3ddc29d55039fe60ccc8954eab8f7e1ebc46288cf117e3aac4a993392a06159ca7388c103460674a1788d711861fb438f872721dd540e99c88bd26124c2ca80845f1d9240a49fd907f11ae3af484c4eab8f7e1ebc45e923f0aca159ca7388c1033a4b1c0d2942f11863aac9b05501a61239a4985543d917a105c88c93091d9250f2a7fc8bd117e21bc763911b20fe13047399342a9fb4c249858e691d92446aa7dd3e1235553dea4688bb119e51eca7b886920aa232c13782e526ba4b5445f54f9917a105c22c9308a9ef22f43e188cd259622e420b930908b222faa7ace5111b553ce460861929e3165c81054ef85b653b61ab912a9d574bac8b28eab243153ae17290d8a9d3345c9f08d149f43305c6158c412546481463b8fa1277e4a345ff8cd71e6a4a849538c75255a49fc5b78c3d16ae309c7e48c11160e3024603865927e54906963819d2481539e27294aaa9cb46cc3c78e42a9c731bc8068c6ca597232c17292caa7c34f847b254e18fd652aaa6fd10d2855477e8ef88cea9bb30244918c06a9b72fe40f08bfaa9b34e8c82c54d7918a53560d1930ca9a7067498654bda97a22faa68c4df2399533e52a80d914a5533645f87e1248541ce9cf8a5514a6129c83954cb94aa1294529541ba54e2c1ca0d92aca9932d5c5b754c7959e51d4566541ba8362dbaa62d1b30f16390a883ccbf19824b76150829f1e19490692092dd220e3bdc78954c3943e027451054c1900a4d6a839ca3b270641cc50f5305986a24a461951df8e624cf2a32d351283251927afd025267941ce51d88bb27064e7c5108a5320e63d7aa51d0251ddd5236a4688c502be231445d810b261d523e5fc864517f5529e3c08643263d4426467902522364ceaa5fcc351866083410288d89c3f22ec0258e1ea91b51eca4688c51176042ca5794bf261a22fc272856b1eb622ec08591091ec20214041807d1172487c87388cd1efe1fb4a5388c1239a165c2cd88c3033e4c1c46b8f271e1e20d443654a7a58e21b2884c8bb021621a443687eb221152fe46288bb021652bc45f84e50f861ebc3df88cd261a52fc133826f04da233c46594ab11824b1c0ce81a5034649d43be8eef294e020c45c83f1291e14eaa53c19d11864b1c27288bb0216529ca5187ed23bd3bbe7779194a4eb49d446154bf8f7e1ebc45f84e51176042ca5f8f611efe1fbc42d935d24a646cc89e88c1033a06940d193049ddf3bbc82454bf89ca22ec085931d221640c491a88c102e2494c82a94a6a97b44f48e68599297152ee1b09130a9731de43c18f12a92f2b3c7b78acca60b22ec0b891ab260a4904818853aa3bf068c0d288d7204a3c848ef9496a96f068c46054b5981207b460354b3a302230a983d0bd23024c1aa58cf272301477e8c091dea21322ec9639489118252ac80f88cb0a7e09bc88454af918a058c98754ada03e2302a55d13d203e52a64a2853ea94f4b1c43754a5a5ba3c4a7afc47b1ebd528e45d810b1eb601ac83c88b90efa522c29a54a18c764b6aa4fcff124c15276714949b9c823c42a4cd115121e03f2a4bd0bd01f9525689d88f725ed524e29f85350f06407aa45d48b1175524613788caa91b22ec462810b261a22fc45d948d0fc221a445f88c5203a230c3f084e50f5e4d14822859f11824064a2392c7034a068c813948f9de63bdc8d3548d918a042c987548b87e240c44658e1f84de442a85ec28b05223c32a44c83d106650b2920d2dd248151ee46a88bf0fc251ec46288bb2912042c45e88cf10de21a477e90bd2182414499c90191d8e3af426f907f25f142f645f87e1117a490c45c88cf217a508c37f883f1d8e3b3c46588c3267a4c2c9ab80431eb61a447b088cd03a208d497292e720ee43f42788db71c3e38ac9a28f1123a20c2c8df8e4726bd5226a3d930ca4ab40c402192550a69521e96792fea90b30d41058c32a9074b3c98e54819e523c32a3fca1f08f628829e4d39510a13b8e967909ca8e72dbca395469894e51a2a3dc8d5118a51ec0d19173033e230446188bf0fc2165c822886910de3b8c77e88c1117e4084a0a93c8a8fb43f47158f10a8f7235446288d7117e1f8480e88c328f320dc43754778fee44faa3acf6f1e5e4542a39d2ad254e3cd2a1ad435133951c67878f29259d51be462815f263151b6930936ca8d713cc45c5469a2ce126ca33cf271e1d41b63e187c7119a08e4836546589023c3aa31c7fd227d518617590d8a8bf019403488d8a8bb20dc438545b997e1ccc6604e399c724bbaa2ccf5b0ad5515e2e19344a56f1ee495b88cea8ab14f495e8570a8a70c1c788544fa89e4c2aa28c4171171513e2b29362a89b4094824544b9ede502aa24d1672249)) (q (ReplayFast.packedGroup 6 0x22f40ca88c30c0a167c2ef88d70ae23e243d787bf1ede4b4c2a055b1a42e22fc45d83f90f1e1c2c8c1854122e224542e587e1268a20c4805940aab5f22ec46a87e12b4d56b618888ccab5718b480355a9ab1a4d72ad2c6030c0a56928eac47923aa4f8aad3c8d50f1e1c2c89a55a591ae4afc46055a39186568630186051182567e1ad88d6a7130c3c16e8340a7eb3c448418307068945ae1a18341061e420aaced59d11aa07040dc88bb07f222fc2c384e50c7245ac8b892fd1fda399c73c8457089a233c9fa86b70d56233480390e520760c1c187856b0ae23a447298fc526ea11bc7278473084a230429f938922fa4fec8478624a2d722fc27288bb07f219c492885350a8222f448a8e95089a44e48e693091cf2393c2e58e6f281643ac460916b20163a6474d835b233a20d446b559d91760fe43859171119e4fd446688bf0d561adc385878f037e07040dc83f90b0e13949bd85411c9e3a547e2831521ca401c7ba4f1da0760d027e2ce790ad615c472988daa53f0524720cdb91c81561e467930b2a02561a9dfd1b306ee44d2aa4c8bb0086461a839c6b5119d523ea479072aa8f551caa493be9f435524aa38fa0a4f7552493d5203aa92480a947d549251d5516aa2948f253d4a66a47954525314a5eaa2948f252d3d267a48fc49f7b3ef478e509f9f7a427a959d48f25654e0ea479382a353523c8d451c1a91e47027a5d48f1e953ec6a478fb09e8b523caa28f449f8755147e15267a91e499a937cf4924dd4e7ea47939ea4ef5514a479276a4f3552493c5273aa8e49ca7dfd5451f7d4a36aa3928ca537551c94d5201aa8e4802936d54924d94a86aa492a0a56355249585271a91e551493852a9aa8a523c9544faba91e55147d5559baa8a2b12accd545158d3d667ac8ae0ab2f3d6456f5595a03a4c32ac9d3450bde15c2ac8cdb725cd563e90b901f24822302ac6d1b3242e4c340e6862d028e14d285fc8bf0b2e42faac5c2712701419683288ceab13467c8f05587a5d6459499e86f7282540568b988d70c1a181446090151185561600988d8ab070b947214f7da03e3dbc7be558191820d7c7178f82aaff058c2b8557da062010429b557ba42e44349a590811d864862abcc44d268555de45e921926ad55d638088ceaae7233c357933eaae3153c2a188daaadf01ac14a9114aadb3d6c20d922fa45e4452ab5c10b11761c1422b93faaad346cc3ed93aea0734b3c9804e419c8240e2ab3d3fb11ad559622c84ed0b71558e3e0931eaac3230c9b0894b26c5557e02088baaabb0c7416c8346aab7467c78787ff213155660ed863f1195555e6ca88d8aaab4cfc8cb8ebf1d8a3c3aaa9cebf1cf63c3c38e88daa7970b7c9e54fed91760fbc7f65551a4fa3f4caa7d305274d5536188815f2a970b9c1a05009852a4024467553791aa48541349536a813066ca0488be9f6720fc4364f57a6ae3d4e81493389f7b3d647de8ae51ea62b3448a8ace9e93523c7a48a6f14da3d5c7d9530598924c146255549993a55244658c9f2762233aaa4cc9d249e327aaa3cd0d2076342a7accf592a8b2aec2758abca91f267ca4788cb07fe2672a47c99f291e22ec026899ca91f267c1fd899c9ea72b7c7a94fb3a73e3ecaa0bd417291e232aa57c587295d550e137912aaa830fe497e551d8f5e511c7fe951caa7f181431c4dcb8132025c9678ded1b9554f64939312aa77287c9f18a20aa7308c4a96d52d119954de1318f0caa6b2fe40ed8bfaaa5f407ca97553391960fec1f793f103a222e292ed25d118554c62e8952fa8ea3e0aa96c06b223d54ae11d92eaaa5309bc9ae5527829e230aa92c6030c71548e7ad9115223e5142a90c3792269524646a91b30efa52449ae551fa2164bfc6fa8da31e19547674085729c9b393446b5387a742481a7d8cfb11e8e4e1aa8dcd9f226154661fd83ef2a2f22e4a8ac1d125c9544e7b7853caa23450c48f92f2a75f4ebc1a0550f8e121c049ae950d85ca232aa85ca550956294aa84c7d52329541e79190829e9f3d3c461550591aa22ec92f826722553d3e823934ca90f22ec29e8535203e40c4a4388c0a95b08c446594a90efa3ff28efc7bf0f5e477ca5654c58f1a5244a62522f852a23328efd2170f5e4902994c2312475485e8b99216a1f7074c4655089851a0a4c967525b9d623c3a815d1b324764ebe46793af25d551ee2b689490add53de46786ab0e5a4ceaa7ec41709e615aaa46d48d29fa53dca3d886920aa22fc3f0902b286a231492d8fdaa05722ec46582ef04de4d7292bcebd213153f6a7b948d117a231445d947b02be1f0c3dc87c7119a4c64467946105ce232c1a3943521ca4bac8b282750dfe53f49ae912b0ad241541e4886f285e235c41a88c124ae22fc83f8eab8b364beaa7bd48d118a233ca7b8eab10d221b482a902b117e139496a931902c6422496185711ce3230478494e0a11322f446788690fda1fac272943510da3b1c8c28f670e621c9c812908920fe104c9ab8e6d1ce2126c9b685710a8e498487d83ed0a1a195c994502b918a50d492d88bea8a70d0c1a282d528a5496e4368ec710d21fb43f592c12912230480f925b11ae067c8b988c320563af4877525b9d8e21dc43e902aa86b233c99e895326713aaea7b948d117a2314467947b0f5e1efc755931902c650d44a986ab267222fc27294e71182) (q (ReplayFast.packedGroup 6 0x3af475d932eabe31ee43e387c3119a57ac43087af0f7e407caf7c8bf2576139481388bd208a230c0ca94eb11960fe4ace95750a8214e43188fdb033e438446b55ed85ca0d02af5c8d51146233aaf4cda12165579e29b89490a71579632c8c06abc71bb437b8f0eabc31bfc4675417917e13cc22c92f8a9b7536ca0b88b8abbf335c94655dd91ae20dca26524b8082492aaedc8bf09e6116497d55d9919e0d6c97595d7a49e1bfc89555bd832a56f2ae6c8bf2b9a3c4aaead02511ad399e97e8e6722e1574e0d1946ea7d32d345a793e90b46230aae8c5992689571657f8afd2373154c0a988c2ab9b4004a7ac59f2689448e46187ff0ffa48648239560aa97057caa554fb91ae068c9614e559dde48a48ca55ad8d5e56b27f4c1a327c3225c46b54c189ca571aad7c2e726b946f641a88d6a96352c478751d39a3e424479d50138f0e1fac98f4e7b9812195460350099182165c9a54e65918655c441f934d2ac2185425688da9cc33984732856aab3b22fc45d88cf0e02567435586b720120fe473d816302be139429a94a92306401c3c3877d0cd2404c46091d3288e56c47419345239a1fbc3f6844326260d6c9fd88d6a3a722fc45d87012b3a0fe480486b70d5613940af8163295214d43c3877d0cd2404c4609007230655fcaa692bd10d61fbc3f6931320160d6c97e88d70886225c71fd0252339404e45f88bb246e140c27e901f288e404c8b8559d91aa1e3c8604e7b917e233c35a86af119a39ec272830f207622ec38090092b3a40341fc8e3f05ce52cc1a191d3118246f43c387eb263e4be443590451d5e230c0cf88d7106a56ba8dec8bb117e230491b9217237a4be44359045282a115ca4488c31e26067c88788d7112e4094a6051bd918222ec3f787e10fda4c4c80583c9237a235c8cf889727c23fa28e9d4b3242e573c0d1886b11ae1fbc3f087eb112e4f848e94e3f917e233c35a86af119a39ec272830f2076402445d959d201a0fe471f853f0a7216148d9878f0f0e0d0c72a88c12b9e52cc435921703461fbc46b9313112e53ea72ac6610cd21df43c391b3117e1ad435788cd09ca40ec35586b711761c04804900d07f248dc72a92d31e4650548b590350fda235c44b9025233220d4787919f100e4cb272ac8bb22e2404e237847508d6236c809947b1ca239548918f0f08ae1fb496651239076448a71fc8bf119e39ec272903b0d561adc45d8701201256741fc8e8f1c7e553428f95cf118248dca7a81952b9a45c48dc8457233e20ec80f51b9917e139474787eb263e3abc8dc95c4ab9f4b1ca59554d8a6a15c43c3877d1e12486a747ce8d1d1e15c271fd0091cf640ec71f886aa9674c64488931a9c7f22fc4678e7b09ca40ec35586b711761c04804959d07f21fb471f95cd088645c48dc93189c7f22fc4678195122253d4460931b0346235c44b93e29cf7233c35586b711761c0480488bf2b3a0fe487291b321820b9c73d8195122213948038e3f1d1a53d4460931b0346235c44b91df27c553d645f84e51186142427e85070b2e4114a2387eb203e411c41e947b26c64d3473a94f49cf722fc46788bb0e024024ace83f909ca573473d9170a7c721b443494890fd6563a73dc8bf0886115c1fc88cf21ca1c048d990c105ce38fc8038e8d0d561adcae291b9919e46e446081a311ae225c9fd51b99c9e22fc8cf85c10a1211ac27e9345288e236c3f59013203e51eca4486891ca2448e436873b2669573645d83f925f9402645d83f9117e233c38095cb0d5e233418884e52012066cace900d2b9a3d8422b8453088622e40359123231e55bc8ae8fa31c1e46e47ed88cf0d5e233418888bf09ca1c04804819b07f239ec71f8e830b8223049f1931902c6571c8c187870efa44dc46a9447278e0d84a594e3f8a7e14e40b191b321c939ee46786af119a0c4435586b7117e4d143f7885d10c60ef4a1a93fb2052235c1c788c326c639ec727853f0a72058cab44e7b9cf655c28dcc6af119a402435a8311201a01ac8aa81e103be463c88f819b117e06d490b90e5068a46e48d98e3f1e2243049958f232a9a3b0429c8f0f1df2511cae793451ff21fbc0c383bcab9f16ac2e088c103464b1c46b889710e5573645d870107f24bf2ae5c8bb089a4bf2ae4d045118546f68de85ab23c1571e0b1815f0a69571629a81632631570e2a892d2ab83057c0e655bf88d24752adec19d039956ee7ad856aab7301ac8eb95b78f862332adac8c30b2e3fe2aced59d1156233aad8c861288e3a0c9a255a9aae251eaad9cf5b23ad563680f8538ab5f467c8b8559dab3a22fc2c395af2b1a56cc4a988ceab67139445d83f925fa3fb47b0844d117222f4804956f222a23343e19458ab1b22ec45f958d11aa1f84ad3558dab5e22ec2c388bf0c72485cace81cd2b1a1f84ad9558d917e1394ace88bb0b0e18e41fc95af2b1a485c0e695a908ae110cad891712b66415498985870c7213940af94a90b9623041ad93fb11ad56ce45f84e507f24d140af853529521df4741944710d156c64a988ceab5322fc27292fd22a6562c82a95a8ab5f161c45f863909ca56bcad888bb2b6622fc27295b4ab57065446155b5a0aa22fc45d95b5239a113445e81951186180c30288c111ae0d6cad59312ab6b415445d83f90b564bf4ad5958b26e556ce90b88bf09ca161c1fc92bb268a) (ReplayFast.packedGroup 6 0x4c6c087886f286a47ec88e8ff305460c8c1988d8f23c957c61ba905511ae0d6caa188cb034657c498c83b710de50d48fd829f223957c619995f12a0554be46b835b0346494c056826d26364b3c19995f129f5576645d88bf09ca230446b835b03462334aec91b305ce0b9416e85350a7a232c1ff83f11ede54bcafd909d2816437c82a87e124a609b496790751b8236d485955d9917622fc27288c106b6068c466960b2bf64d147bf8f6f1ec257640af90270a7e5574b0092cb203222e474283dd0ae55766a758341119608e4aec5273917e139446088d706b6068c3dc87c3119a1f1c3df87af24e6401cb0595fb268a4aec7f38f7f1ede44dc45e8f6108ae562ca5694eb11960fe43c78540a95b233445c806b09ca057c813853f2aba52b4a9983fb11960cd46fa952d03a242f46d092e6ab1722fc2728e6b200e0d6c466912b2626562c0598de923aa58340af9601204d5836a7588cb07f245c2b05d0550fc24c4a939c8bf02c6161c2b394b3117a11349845075a0ea3824726527984620b941a44fa79f4e31049518c77187a49fc63a9279187249f4639927b24e6334466b5609a31e0cd47f94e079c0e383488e50ed94aa294ca65916711853fc69f995c51fe14e1e95392a517524e8caff9386ac073cfcafeccd525374a6c68d560591723e9400d9264a413287c04a8a209f833f04acd54ed85aa53b2a0ec10b26154cbe7888db12bdd56c65d48185174d57c670493689c033814700911cabd71ee43e187af0f8e2184af588cd2be246cc41088bf1efe13947b093452b62233c455889711ae4cbcb00815f0a665072997c8bf2366058c296941da9d6232c969941511820d6c0d1912b226e575ca59931b117a02b4ae55601919a52b41918321117e13949a291b32aba14fc465823129d60584b00826f04c622ec95d8fe707f622f445c952d03a201ac85e906725ce546400c8da11b02004c6d2908311b2389c08381a71e360f1c9895601aa6622ec96590311172442ca0b810b117957e6818910aab633bb4ad8555da5a63a0ca5454ada3660d1c1a4816302be52b2af8c7af0f7e2184af588cf112e235caf8901f1ede23041ad81a32bf722fc272940b268957c646787b9112e235caf588ab2be222ec3e187c710c22334afd95e702be0b9caa5955d068e08bc11b95f8abeb078445c55f986460c640af88bf1efe57e47b08109021653e445c8041218e42cc0a48dbd1afe3c4446c81df1b164b92afdc8cf112e235c45595f111761ee43e187c710c257ac46690312bf6057c173954b2aba53ac1a3822f046e232c18c832307e222e4afa90c7216605246de8d7f1e22077c97280632bf2042446c55fb919e225c46b88a32be222ec3dc87c30f5e1f1c43095eb119a2b94afd810b2c0250749978c1d15fe22fc272853d268a16142b3930b162a48247a1cba90be22e9a904c8cf2be222ec08588bd117e21847bf920911562f6c3e188cd29b62d9c3d787bf292e565c54b926f2b322b6c57b8af116222c2c7e793e916be2ddc84f8f43214a2d6c5b99289250e49ac272934507ee0fb43dc94e314da33440878109112e235c4328d572bd63f648e588a31a8a3f1c8e98a3b1896429cb0290ad29860d6c0d18c0327063ea47dc8fc12b362b5c5768b071f922d5c5b7928b212e42846008c172bfa4814b018b81281644dc7d08d83015a52fc896813721d9482665f8cc11d924822876d485297e04c47885603917e13949a28f7f088e117ca7187c3189650542e385c9288e57946088c2718864a8cb0195df18ea49fc61e8c351d9a396c84d911b21da581e328932cac0b1f0c46694db16ce1ebc3df94972b2e49bcacc8adb15ee2bc45888b0b1f9e22fc9f48b5f16ee427c7a190a516b62dcc944928724d6429c8568c031f523dfc22f84e529c6312c4608b7f282a523c94e94471f72425caf28fc121423054acd8c012bfa2b5c608920515da309c5838c431f924a8c5ab8b6f255a4a9c79a8bff181a308c61f927f18ea577cb01ccbf19823b24395909aa65f507411882e529d6199caa1834902c6402c19294a9265e3ff2a0ec8cb259653ac45c81632839550e1729542ac03158c2b0853cabff2bfc2a98afcabfb30ac6168c1d1822199c60455fb919e225c46b88ab10c257e2aefcc7724f24a84aef55e5abca3022afcc8bf09ca409c98d81a3033e572446055f59ec23dfaaf8c7c32bd62334af895f72bea233aafbc3ef07f241c696588b8abeb225c46b88ab2be21ee43e187af0f7e1f1c43095eb119a3f9cafa95c720e214e480f8f6f118242340d180af263541c6a7588b925961c04173804121ca0d1c97090c703c23dfc95d8f61117a01ac97255f589ca22faaf8d5f109ca22faaf7cdbd216557c6af895ef0f861ebc3df87c72bd62334afa8f6f20e214741f783f9200e22e44659533046209a413188cf112e235c1ad81a3211a3e0c6d18f0d258a44747068e05231d41c683895ef10c2571c29a8631119e225c46b81a329664aec45e5071abea1ee43e187c72bd623340af954b0a4a53ac467823911961c049718ef92b6157d6af787b90f861f1caf588cd2bea057caa594eb119e08e446588ab112e1c041fc88d70a82068c2b394b3117a41c497e9171267e113c81455f58a7a14e40b183f929d6232aaf7c7b90f861ebc3df87c710c257ac46688c1203e57baaf9cec91e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x54c8df56f1ac6622f4ace8f92addf139477f913caddb40ec43456eb87da14d2b74d21726355b9e98781cd0b0e485c31c56e5a0161fdc89556e3a0164122b70c6af11955b7e2c39524adbb4c3430196a6adb74034aa556d9889a22faa22c3091e2150de4618eef286e5112b6bc8cf11464ceab6acee91dee14eab69c6b511955b4680591b3102a4c4a71cce3922a95016135829128095b3e4348efd10dd5b3681883fd11755b2e606927f185230f2b64d1b3103a4d72a69d4d3118942ee92790baa9bf068ca6f56c7915621a2b62c58f0c71492e92588baa837230c5d395ff28355b0e9d688bcad8323348aa9143045a365aaadc1a32ab62302b55c8c3208e5aac7a756bf8462447a917c8bd20f24f1c7ad8947245d5af638288cead7742d429696baa76f4edca8b4fe1919e3f8435892eaa807042ca0188baad773a142b956b9919e226ca005245833a067c92288c09e031c1489a4f059e0a3c049a64d9f9b3e4492b5bc8d71c365ad61c58e4cad673c249b356b191823e0c8be91510a795abe81d831123ae5ab620f88cc9f173e2c47493529dff15ac77f8572ad573b3c9b3546391aa1deca3155f19c1637e4af856a9a27e173429e55adab5a43929f6d63f27d95a9e31c93652c7e0732a98d5310b9a2302b52c4e528855a8e0858fe49d033bdc7405507a3664064a838348ad4342049a684af1d9a157c2b0915d236140560db963f202a3e42aafc459089a557c45c569f83724d92b4ec8bb0e0a4bf2b4dc8ab10d95886b1088caa75b107c984500da01a4eb2b4cc8d505de44aa6fbd0831c9a37dc99356978e12233aa88c8cd1c76391ca8856958b1e1ee431c85710bca21b2b49d16b210624ac1a35691a0aa4be2b47c8cf114e4642b46c8bb233e4ba2b45c46f08d643aa8c8d191119d432620f90c8ad13233c97595ad275d5a1e4558fe29d2f3a5c46d4e45a6de391489256859eae4ba2b41cc1f29ba3072b3bd67711855a0641a886c9b4f369c898567f91863b5c41e8f4eacfb531489e567ba59622eab3cc7eb242e47849a58ef71e9e216c42b93e2a463230c41f9230acef20dc3029080ab13562446056758c8e22e2740c5731d02418ab39c35924a5497e92f826724a559c681d91d6acdf3c2c8d8566d918212048f0566ba8d206749b7556d882e55b2b34d0470ad94436886930caccf057c9875665917a445489d920f052657c2a21c043288656628b7d16f20bd566602090310a6948069008d189f4347bc7d04fc58c5a3f127accf5915ed566e7ac8af4ab2f565c57a4fb79f6e566a7a4cf492b3149be9379598acc71c9439488daacc305a497d545389ee22faaecc45f2bb154c68059530a60f4c1c45e5241a42e49029c4d38928a5573eae788c4aadb55b445e550f8e0a543ab2fd21d117d58aeb1588d6ac8f591c45e5645ac8a22f2809c4ef202555beab788bca9231deca485579aaf222faa99c3f92a6549560259254a0db1ee4836548b87de522aa77d4ef11a95936277964ca77f1f8c9df55d3aba62312a59d4b311895166b1f9458a92b525445e565da3a246fa8d6d1ad1e19596e461819f071e46fab2ccfa5002e4992b12cc23184a589460f56578c0a58c28eed1dd2cab0d6cb285653986a30cc6048c070d02195478754f1a9e22302b28c7e120aa494ab15c1ab2c554c8e99389192645365e6cb88d8ac9f0e5c7885649ac922312b26c7bd0c7a404ab25cc11181a309c6118c4329c5412e391904aac9316547f1564788b2106498451efa9b647bc4665645889a4c22857c8a5215d590e3c788cb04764baab1ec83f10e5498e1a092632c79590682a83a523f621c2b1fc5912c7b058c462563ba0aa47ecb1a963106da4142b1cc8c50c064d92b1bc8d50f1e44d2b1ad00b2c6947a629d83f723d158d68fd88792c6158ce45d83f92b9558c646b91731fd558be82688cca09f2334147904eac5b16440af8fe29beb442c6fa92fea7b34f64460502da69240b49a5546b917e3d84041946b25f158ae1ad8ff2aa5b54b445e5629a0ba4602b13d00b06e64142b12cc1d29ba4aaaa71cc3f1fae5844a7156239182467c9a35621a6562544971551b9b4e546ab0fc5e50ae158767ad856aac370c3c78854e3a3a6538c63a95deac331f0c4365617ac2e22fa911ce6924453c5e0678f16ac2f4be473584571e1d58568be8148ac273f5caef8c752c2349fc7ea93051871583e20892469cff39fc7408570ac1b230430191d5a33e4d2aa96d2f5121a4452a56c83d2b993fc60a78ff0ab173a0c78953d7a7ae2302b00c8c3106e4d32ad7d5af11a957c66cf8f0caa87550c46a4ef59de23bd48d3509d9dd63b7c789558391aa09bcac14ec3ac1641329a4d3491d864d2a717d24722e138ce7198e2f1fe53fde7fb8705117554be45e911522760a4c8c04df3a6ba37cc989554daa9a52a2ab4c8bb119e1c047c955d9888e4fea939c8c10f7257ac3e188cd0f8e1efc3d788d703460d6c45f9273117657640b185870ace53ac98d94b32632232c45e88cf247e4c24a0e9501286a08e439c90e508be3b249c483452ad23c3c19290830e563c8c88e944723f60eacaf9886f1ede1f84a97909cabb349cc3dc95eb0f861f1c3df87af2bb154be46b835b2a86232c0d1952f20aa57c4967914b1bda37acb00815d02c20ccc19e936925e2363c7f3cdd523c9580646b835b0346) (ReplayFast.packedGroup 6 0x14247aa934b1e72121499c4ec391823cc47d9925ba03e40b2bb2c44308ae5bec46582e52eca496c0ca976711863b0c46b87c3209a402c1ad95a11f6616acac4525b8b0e3f8abb2c8cf2df6232c172844308ae5d94bb388d70f8621b4434973b0b5a16ac35486b32ed2230496a886910da475c8ea8587082215c431c8e910c1646bc923925b2b815da61ad960aaecf54d43e1886caecb161c7f14f8b9f1622e2bb1d04b267154d646788352a6a5002bb0c5710bbe4d12bafd1e709ca1e0c3bc93c6aebb23048cf880b23c13d4680f8540ae8f5d1c4678f51119e1ac422b84430f6e229cb9d886cae8f233c45397469f5f565c99f8fa7834623047648fa6ab2f233c78796390dde4cfa8b9d00b213158e60d188c11e1e467c92b5747ae8e115c221963911ae45ccacb93649f4f3b1c8685597919e1ac422b844303462304b9d933d22ca504c86854c98a72120c80451298b1644a28f7d1ef29914fa69f49596a8374fa4a0d5625a3de58927e0ca971f815bceb798fa6a70f4fa49c34fa1a7d25bcc7d05545a7d22a5caa25299952e4a6294bca97252d3d1654b8f449fa35bcc7e85267952e499a8feca9723f94aae8f792aa9e6747bc7995277a7d22a5c93b526dade649b2938ca9724e14aa654b93e925513eae9f48a971f5549ae8f7926aa40f4fa49034fbd9f7a4fa47d75295a7d23ef494a575ba7d22d5abacd1ef17fd5d5eb798c729eb33d64587526fa4de2b72baacf5916215d4e9f48b5aaea34fa45af574fa3de3002ba6d1ef18055d2eb798c74ae935bcc63b4fe1a4de2b6a9f5d05526895d1e467974711aa22b438293eaac73233c3588f5e9e83302432e8c06ae8f5d1c7a05551984e30346219550ae8f233c87187bb1eb64624272856a9e83233c4538f40ae8b048c0928f10ae7f4154b8c4f419e82115c221973f11ae5d141c788c32e8e58e48c495251fb61eec46786b109ca15c42a89493090e3e4aba3c44308ae3d842269747222a5cfc46b88c106b63f84ba4574184d25d027f0c8cf0d624bac7f087010e12232c172912aae93438c4675747919e229c7a088cf0d625d141d0950f25d55c0e1319702ae8b47ec3db886caa7b54f4929570794aa4f74b8354b19ece20d4a5888c2ae8716b42b54f399d8e3ce2ba0c1d720f55cfe46786b11ebd5cf67ad91d69e83233c7a088b30d62115c22192eb2e761c143808709090e232cb9e973ea9370d2c1a691811e1a44949b6816d29355cfe3db8872ae7b235482a85ad2d92485491c573ba67a45947638f0eae7337ec7ee53dba7823c3cb8b96230e52392c74793daae6f1c04384921511953d062218457119e1ac47af93191e824cf48258337264d3f86a018fe09ebf3d7c467573591aa235c467835b223a44ac8258709267d36ce6d98db5237d3d7e44e8f5eae670a548ae55d39156574ab98d45326895b2e8fd87b910e1551e1349714abbf5bcc60b8c13185a31049518d872bbe551c63a96832d955cbe1ad8f82ae5b36c47885637ac6e1bfc46a51598f6a4562b95d4c31175445e37f9116ae53287c4858a20ae4f3034aa8cc232c275bccb0954a59df252929d4d3a92aa15c969378a9727d247bcb798adb15e22c2c8528b5b16e64a749c18fb91f822b5c5768b071f922d5c5b792ad250a428460088c317524f7495392b31e6a47f45ff8fbf18264e84613920718864e8c6c390591e66308cb09cc3f2c255c8e9e3883d1ff95c8646180cd22495c7e8dd953b11815c763dc88a710d9566e83c89470ae13d567aa88c0a9b724cc1ed56e98c5e5ba27decf59162a3ef27acd26f1eb22b6ca6d88c12b3646969f28ae4a9b749bc7ac91b715b54fa69f488bea3df47bc46594db234a2332b8dc4f50fca4be292dc8d520aa56bca8780bd26724bf473391711d8e3afc92d526f952e49bab8cc8bf09ca40faa64d6f3117e4fa45b38b071f9a2d6c5b9929d212e4284600954717fe3cd495393a1255a3f2ca64571791763c3c8cf86ef22e154d63778f0ea34b4694a9a88b8ae2b4b9c6d28f0caaf322fc2cb9578ae2752e489e571180762362b87d03b275d5c36b8688bea9c7309c6068c431846361ca71570d889a4be2b85c63d2ac53cde8e98fc69e631ebc7984fb7918221b4798883f1e1e407c75e93469e733af47874f31907a21b2ae1d4c12b8655fa781cf071e06469ab55c8c11daa3b6427e96ab20594756460921727c650b48ea522b917e137c915509f9186165c90c9080aaa7104420a95529e933e9400e9264ab2f47bcacb938314de3ee47a48adb15e22c445858fcf16be2ddc84f8faf21264a1c58a90a516b62dcc94e92831e623b5c7ec93c711862ea49ee909725663ce47db8c0315ae2bb45838fc916ae2dbc95692a71e6e300460b94dd250231046c388cf152e22ac44b91fd17b6235c8e58fbf1e6a3f1c9d08bff240e304c9d190591e6658946148cd129c65c2665f904b19815c1e25788c2aaa7554cab95705a38a1524ac650d39182230c2cb934d0aa2411c869901f1dd214e2b81c359262d5636969958cae032c5485254dd982e30ac6168c1d29ba3042b7fd00b262d57f695092b119ae57f2b7ec3591fd55bee467870120c95be69288f92ac6722ec3809632a85b20fc41a942cadef1e342c584e52009529e3f584f9294d57d632295f4adeb0c141868f10a75b4eb445e56f398de403463653b9a772)) (q (ReplayFast.packedGroup 6 0xb94a8793aeaf533d6c8cb57a7a0965e7ebcf88cea937230c46b838f1fd64c9c1ab949aaf4b3cd4bac8c132f2d5e8e1a588d711860e3c27293eb23a246fc92e8df7029e3706bc985709f17235c461838f2eda36cc0a78f8b1b8246fabd0c8cf204a4cf2ab4c8cf008e010446586af2ad15e7e3809572a9370d64a4d579daeb62c547e4546791864604a3355d189ca4d12800cf1320025742bcdc143024647dabccc8b924ca3e94008801711b15e5e7998c292c4a5e5662197949e933d2445c53d591824f5478757959b0e584aa33d25d1b7e4db2b83ca531e2e5c1ca33560399ae580abc9c9470ae55e46b838f0eaf1f0b9446a578d918a233c45585871fc55e2e43993391e724142bc4cdb91b7646fabc3d27d2ead40268f08ef72011570eb1f8f5d2b855c16460819511860fe4b8290d32afe5ba2bc2c8c30fd6057cb0594b32016485cb3f94f0ac3320d4b0c4f379e6e472abc1d0972efe3e82bc0d0972eff4284ba75727919630748f69726aefb1f8446a835b2c15538e4658c1d1cf6538abbdc15f29655de62c397769e2f295478b8a52ae4f309cb935777918a22947f1577595fe2bf4acbc1512b2d5dce7e4975a9c47425c95390a11e6a5d3c7115771a56647f2a7ac4df29e9570680f95c09fe32bfc7f88afc9c23287c23c8a209c17382c7089630aedf0d6c895576d9c9a0d5c78850cf9e6a5d62acbc14d11b15d9e4358ecb2361478e2c391e2aecb5d1c4679765114622ac44b88d5118a235cbb39597032a230c86794b32c7e13940af957f238a573c3f593c7200e5dae3f585ab2ed2582c460900b0a12570691a8483268d573eac9886aa19f233c44b88d71156231445188d50362485c0d190cf2b13230c460859708ae0b9c17288cb2c9a5aac27283f92cfe5632867c8c3119e22ac462889711ae068c45188d508ae110c86790552a1e56247d750cfae322302acbc8cf2eca225c46b88ab118a228c46a844308ae565c8d982e511961c0435783f91f5e5304a5955978886115cba397652ece233c44b88d71aae228c6a28fd923963f1c8e988ab17b6231446a970919a211345378b152b2e41542d685ab0fd65da45b388c116fe3ef48dd90cf1fb62b948db8fe115e25d54855975116ee424c943926b263258fcabf93792aa6232c60f958314724e0c7dc8fc115ae2bb458690a52ea62dcc94e9283215a5d347d49701160e3f24bad8b6f255a4a14850974f182e30acb9293c70aa2573ab80c8c115fa4fcc2ac95cf8a1248d489e8ee989063ba49a35553919e22ac7ed85ad118a115c221870129c252a498685450a0e042caa993aa9c475d64aef56599fc22bc4baa90ab2ea22ddc84993831f723f0456b8aed161a4294ba98b73253a4a0c856974d160e3f24bad8b6f255a4a14850974f182e30ac7de928724d63ea445c92b323fa3efc9c38f352eb2304c6138c431b0e584c6118c0d1e66468cb2c8faaa19f110c22b9747119e5d9445188d51156231444b88d72b2e5da482a819f219e388cac4d00d2b11433e3f585ab242e59fc46085ad2c7e057c91a84832cf156261a183c92c15565e58a844308ae5d1cbb29767119e225c46b8d57114635147ec91cb1f8e474c4558bdb118a5c24668844d14de21ac8fd95971196307cac485a716ce3ef48678fdb15ca573c4608b7f2376165c89391b711862ea406580d11fc24f747d68af1273e49acbaa8fb921563f04ba88ad716ee2bb48498b0d2e02429cba990ad16e65d3494e8fa9212e4284ba78c1718564c640b0815d234630446138c431b0e584c6118c0d2eb23cd495392ad16de5d6c7e493851f7e47f49598a3902164c32ae7c8c511ae433c8fd88d506b6573ca7d912b2c7e098c6f495931186474492e50cfa58e067c867558989ca4d129a5c4570886485c9639489285a3c3cbae90012689565e8fd88cf112e235c45588c511461c0435795732e6a565c76388c1261a467c08593aaac1f5c1c5294ec3a742481a711c8cf2a1e3ebaacbd42d2b2d5d9e46788ab2bd62312bb2c44308ae233cbb288d50fc21c1443790511e724ce2bb2c8cf2eca2314bb3819511861f0c826886d25aa3d9c82a91fb1c4653ecae74e2388ae110c46187c3209a1fac2d58fb31182467c4678f0f0dde3edc99c5767aeca2f6c462844308ae5d1c7ec88cf1aae113453796fb11960b94bb388d723961f0c436886925aa5cec82a85ad0b561facbb48d452b061aa45b388c11f8e28e48e98b151c4658fc0af957f26f22b9478484111d8648d47488487248e39f499c4e239ec2114c22b9747119e110cbb296fb11962314172976711ae1f0c43485ab10da5cec8068b151aae3f648e592d51a8a3f1c8e99769118246ec82a958314722dfc5b386a90fd616b45ed970919a211345378343068247548db91db1fb6041c0868ae51d86388c7d986150bca185cb8b960f0ad9388e9c18fb91f8249bc56b8af32eaa42acba88b771f7a424c943926b183e2bb458690a52ea62dcc94e9283215a5d347d483230642232c45c88c31752425c850974f182e30acb928aff15fa053c0a8908311b2388c0ec803b20ce36048584ec3918246ec9c18fb91f8249bc8db8ad715e65d54855975116ee3ef45bf9093250e49acb7d8c1f15da2c34852975316e64a7494190ad2e9a3ea4467886d2e1233447618ba9212e4284ba78c1718565c9457f93f31e12) (ReplayFast.packedGroup 6 0x230c2cb96dd242e042cbd588cf2eca066cba384531172113422b84431ec256247fd955b23660b9c17288cb09ca40141fc96a12e2d556e1e083c5119e0d0cbcf900d1f5d5626bc69173033e068c90b95892f1a45cc0cf88c303462304bd597652e8e066c22b84432e7e067c46188cf2a1e0ef481d8faf201a0d0c1e493132c16556c451963ca8e751ccbac5173a2e6233cbb297472f1a066c22988b908ae110c98c889f2f425ecc80686af0e0a543c465834d05ca5e7c1a183412e7238b41cf96f50b0e519c302937aa2e75d94bc6819b2632233c8b98f891182161c45595249f1345ccbb2978d03364c648f188d7119e0d6c2c38f892a4a5cfc45893129f135d94bc6819b2e8e4c6422988b92f56478c2c384e5119e235c1ad979f22e65b74085810708ae110c7b08f89245e0e34a8d905506964fbcafd908306420c8c81e551b889a3d84989838923e2232c13482631e1a546c97687c32e7948be0cd931923c6161c27288cf11ae0d6cbcf922f223a3fccbd88ddb06464154afd903d826604d46d88dbd207a3e327c4c8d706b64c644678f890716385c98988b126725bc4ab4904b11964da4863814920a60c348be4e17a0aa0d2c8be95fa9f134c6446b922f2f62049c7c493eaa2e75d1cbb2978d03364c648f188d72dba5eac22b844311860e3c8b988c1245e161cbb2978d09ca066c46b88c3071e57b40718e1b1c2e1f0c46784531ec2475c2b8814f237e3e2c8e888cb268a1abcaa996f8a45f235c91797ad077945ce46b88c3071e066c98c91e3119e0d6c88e979f20965ec499c834d0c625e8ab6ed7652f1a066cbd58f61089a445498787c32e795d8e0b38f0c9b4f230c46b838f065e48bc7f9835928cd5eb61a590caaf575d9422b84432f560ed4467950f112e5002bc9d63f2f2655fabd5d78d2f565eb40e08bdb01ca03b40da810b2e8e057c272963f2eca0a4c0cd844d14de115c22184531ec2235c6d3976306960e849f590091f1223041ad96b71c9a45446d88dbd1f195d8e146829314a657fc7ec91cb11ae58fc2729007052a3124467950f2ec623042cb96dd174e5c7c8b99344a7ab1f0c451957f10e620fc2f293d4ae3f2c54b8f8a3927063ee47e0926f256647f47e18af32eaa42acba8815f15ca2bb458690a52ea62de45838fc92eb62dd49448b7f253a4a0c856974d118246dc7df93a1240e2dc4956928521425d3c60b92a71e6a5d646098c2d252a4a1c935928121221394467970919a2347c6a293131be6402c786960525524164bcb8f3323a658946149269187e310c9488fd724fe1f0c79f97492e964de4950841519ae4a6c66a92b12eae49f461c8c3527b61a3499f56dd918213943e1957f0aa217d42f396dd22e6228c43956dd9182165c989900b29e21fac9a25763919e543c46b963f09ca401c1ad9763262545ce0af84e52c7e20743f290272dde14244a393c6aec7233c1d488a32ec644726d3c8d72f1a057cb1f84e5200e5d940cd88c3071e57b49b6912523a21f0cabf855902a65db479592612ed64d12917c8d7061a0c14bb64ee99182165cb1f844d1ec23d6ca2c8eff0f8244f480f92351dd248ba8d7c8c102be1394b1f87c30fd6218c42e93792afe4ce497590d3082210542a18e991cfa46babd6d765076a5eb2b9cc8cb04c65ce489557ad8886115cbd688cf2a1e233c46b88972801585646b88972bb95eb6bd697472f1a5eacb1f84e5200e233cbb2819b2c2a23046d39173079e0f341a4979f201a43828b9d30d113e1834b534da7ac2a2304bc697ab2c7e139480397650526233c0cd8da7090a543cbcf91732011369eb0a88c12f5a5d1cbc697ab2c7e139480388cf2eca066c226845708863d846d3930d21b63ebcb6e913b0f865162b6ec8c32e7e485c80686af0692232c1e4953d2b6a556a6d3d61511825e34bd5963f09ca401cbb28293119e066c2268f61036e40246d387c32e79369e6d388c311565b726d3c38f2a5e0d6482e8388ac2b5eacb1f978d09ca401c46797650336115c22194d706b65e7cbd99614af3f5a5c382912aac2b5e340d1835b2f56057cb1f84e5200e5d94149828d0336113422b84431ec25854074979f07424facbd1911d2be24ad2bcfc8cf29ae068c1ad931307125e7c45891f12d4e232c91382631e1a59946d35615af1a5d940cd94d7089a3d8489d87c32e795eb61dc9764af675ecc467579f86b65ec4b5c9312af57233cbb2974708ae110cbd588d7204a5e7c46582e507720d0480697acaf575eacba3978d08ae110cb0a88cb05ca5ed41a0900d119e52cc0d1819f1f5e2304461973f2a1d585646787010d5e3ebca5957b587725d92ab5c89b2ad557b69b68dbf22495eae46797652e8e115c22197ab11ae227c81297a127f65e7c806950f11960eb4af657abaf1a5eac0dc80ed2eca0a4cba3819b08a622e422b84431ec2478cbda8341068e403418c97a12c2a0d2c84184e50b0e5e8c9f590091f1223046d891511b7a574c7c6cf8d0a7d5856467950f11564ebaae9d0c70632233c0cd90532ba6232a829c04720a65852ae9d5d32df15ed61dc9764af67227ca0057b1919e0d6c88e9313209622c499c57af95fe053c57e5009ae7e5e8abd0c8cf113e5e82bd5d7652f1a066cbd5930ea1a7230446185971e9e434c2419008af5b233c44b97a0af575d941da83b9119e5d1c45596fb1196))) (q (q (ReplayFast.packedGroup 6 0x5c240858a3919a2043408388d71a8a355c7ec91cb1f8e474c27291b715ca57ac8dd806b14de52cc880963f2afe2c549d588cb183e0744118953925de38e4187832f2eda47ec43590550b561faca2e8b672e025c1cb2c576d9b36235c45c976d264e37549e2c8d9278a00ec9734ec58886115c8b988cd05225c1cb8880e508a647fc22695fb2736233cae78b7f11562f6cb84810b1472334408681071222235c6a28d571fb2472c7e391d309ca46dc57295eb237629bca5991012c7e55fc58a93ab1196307c76285ab0fd62d9cb8096589d8b139443591fb224e4d129d5cb7f119e042c51c84e5236e2b94af591bb1aae113422b844324a256741fc93ab2952401499f97170b82173c28485cb0f0e3b147aa93f3186a2d9c9f4571191ae35146ab8fd923963f1c8e98f6108a6110c22b844d22e623348ff95fb27361394af588b900d629bc46797091156573c5ed8cd12e2254b488a88c329b25c64b8390550fd6215c0ee970528ba232ab88cbdb14de0a44b83930d29b32b948db8fe115e25d549cf8fb91f822b5c5768b0d1f9e5d4494a8b7f09ca57ac8dd819511862e9c5b39719162a57fc7d68b7728361fac42b90a524d6424c79a97052ea6429cbac8c1f25962dcc8568a39253a5d3495990971f5247f48508fbf2e9e4e8460b8c13240e30aca6c9796a737057ca5988ab119d51761348f24abf757ec467845708865174b7b87b9114e232c9cd90252d023c3c3779338a737233c45388c111ae0d6ca9e905510d1517646791ff118245cc22984570886573ca2e927326eb233c9fd86ef2a1e3c3c82a8f4d906a21bab65d1e327da3c72a2ecf6108a645cc8ff88c1119e57ecae784e511722334035844d08ae110ca9a8911020e042c086945d204a5a04bd58f0f1e4e1bbcb658fff22ba567446581d12a724bbc71c8e61061e383c6cd8f4d296644049bc957f1ca64dd4213939b0d7a3c7cb8888d904d200ecb8a4f4d85ca139446088cd0b0e54fc31c91d70ae2230c3088e5323024dd48d78269084a0d7c9ae95331e9a3c44b2091710a6a14fc79197891c9e3bb4289545da3fe45cc22988c1119e573c27288d728ba52ccb1f90072ed221a2a2ec8c111ae478cbb48868aa6b1394a9a88d7204a5a047878f272d9654b4461883728ba1facb9894b32c7e55fc9e38803233a4af49dbcee7204d5cc62c3953eaa6b1394a9a94b3261a58fc0ca900711865da478bd59310e154d68f1976910d1573e27288b92bd622ac44b94b311ae58fc1ad90072c1644ac8d7886b23f644747f9905d066a0cbc96295cf1222564ca9a55cfa96658fc98681952b9e230ab65c28b052221b47b391fb11860654a9a55fbabf65dec8ff55fba3fe114c8b988cd089a115c2218f612bf6233c45588c1117201acb65858f0f725b141738f172a7e5684b05931322565e7c43885e32c765cc482593b72da63ffa78bc7b91186065478b56cb919e2304aa582e72f56409482588d724e644741ad964126253c5e46788ab05ce230c78b915d2d964094b408f0f1e4e1bbc8c08fff201a1ad446580471b4d5b2e46b835b2efa5dbc8d796cb2c513c5e145829122d221b482a91fb1be654d28d7d3131bd244aaafdd03b119e22ac4609173119a115c2218307061e45f4afd88d72d023c3c37793fa9b4f232c0ee826921f957ee17388c106b65df4afd51f785ce233c45591f710d2235c82a950f27f55c4646581d12c7e401c9f8816102ba5c42a9cd53911993fee942977ead0f5a1c46251ff918a233c45585871fc55eae467900d04625eac7ff51f7919e22ac07780e52e8e40ec183892b061e21b48fb978da3f657b2ba3c8cf29d64ebcbd5c70111955e8e46788ab06b65df4bcf970f2d8d5cd60ef92e4aecb3ef49cf8fb91f8249bc578975521565d445bb90a924d6305c94092b323fa3f0c5768fbf270a3f24bad8b6f255a4a9c79a97591826577c6168c3518665e5c10290592f324e8c94c92069b7736ec9b5553591865d8c92e54019c4a4b92bc5cf2b22a1566e823959aa2e7233c8b988d50e0a115c22187c311aa233c3f088a32f1554fe44f953ea2e7110c22b917328024154a9a5173a2e658fc2729007119e5d94b9a97a311ae5d94b9a838d1ec2114c45c97ab2e8e5e348b9815f09ca0e3c46197930aa258fc2a491ff11965d04aff8ba71ff63f648e5900708ae110c467844d14de23042cb973f2a1e0e9c6d38359077e1f0c8d78f1724f24f544398c492b0622ac5ed971eaf47235c7fd835b074a369e98987e111461f0c439573591ae5e348b9815f09ca5eacbb2819b08a622e4226845708863d84b9a88cb2e82369cbd181b503463ba488a57a3af1a45ccbb297ab1ec2114c45c844308ae5cd446597411b4e235c272819b089a5e8c1de87c32e7e4faca2c88c10b464bb41ad911d2be244c2bd1d78d22e65d94bd58f6108a622e422184572e6a232cba08da711ae1394467819b089a40ec19794591fe64bb41ac835b23022304b9f950f235e41126d3c8d72c7e066c461819f1b4e0ef41a697a2ae6b057c272963f200a1e1c3be9735208e5e4ab9ad63f09ca057c8c188cf0d5e235c803819b1186067cb9a88c12f4e0d3480457a7919e0ef419797a7264d5c2e969970aa2e7110c22b917328024154a9a5401919e543c44b9400aa6b233c3e188972a6a21ca8b9c8d72f1a45cc0d188c1033e) (ReplayFast.packedGroup 6 0x57ac9b288cf112e235c0cf81a3118623042729785207e1fac42b90d2af0b5d1c8ff819f1186068c460859705ce5e149a5886aa6cb22ac4675747ae8e47fc462917526c95d1e46288ab119d41ee0ee907aa3ff47fc8b988cd08a622e40359747119e1c144509183052a5bb44658f930622455a8c1d1ff2e8e22843f087b910d15bb646786b51f255de64378f3926715976b2e88c2ae8f5d1c8ff8453117245cc466844d1ec25de446788a32dda0a54ab783112a725be446556eda3fe45cc22988b92e8e233c45187e12dda3f6c27294b32c7e460c46596f12a7240ec43456f19ec2114c221917323fe5d1cbbc96ed1fb613943f088cf114652ccb1f900702ba0584434930d020e55acb789272addb114c45c9173119a3d84226806b2e8e47fc46788a30fc25bb427291f1119608c4afd91152d9621a2afdd173119a114c45c8f61089a5d1c221845723fe5de446796ed09ca47c446582312596161c45187050fc221bc43493fb23f61efc93996cb2bf63694a4a56eda3fe22948b997790fc22334173815f2dd95d1e8ff87e108a622e48b988cd00d6113422b84431ec25d1ca0481951222230cb8c88c1119e228ca9a947924e55d1e8ff9779aef22312b76d6ed2e8d57ee91a883b2e2d369645c81d1119e01ac7b0848700924fec99c92e711ae412c6d28feb06b242f28ffd1ff08a622e48b988cd00d6113422b84431ec257ec14a819b1f464452b7ec8d7071e5bf27d1c10b119a0a5445c83112a72232c92896f906220a54ace83f91f461394467819b2bd622ac44b933f2966235c8258ebf2b863c3c4618f29071e526c1de55fbabf647fc22988b922e62334226845708863d84b88979f0f725a5448891892dee13942c5972122ba517497787eb0b161ee44368f3124161de4b9152ef8f7221a2a2ec8cd1196074427288c310d241543f5945d23024bbc436572188a622e48b988cd2f3e4624b7b88cb03a2162c27291ff2d2a24443dc97112bf601ac22b84431ec20394436886923f641542d587eb25de42f4b908f671e6220fc46b9493227a467c24391b326725da47db5721a24a36a4b9052ef9e4e4bbc8de8f0eae43162c45c92e7009215c47849492a31347fcb4a89112f3e1ee4b8895fb08a622e48b988cd089a3d848c482e72e424574a9b95251fb554de46180d3019a0b9c434905526ba54dcb4b919111955c8646787b908a622e48b988cd00d6115c2218f6110da21a4b9d91fb20aa16b42d587eb0d6a4d746f988cb2d2e42f40e8804727f64ce497388d71d8e36a42b8977d1e1e5c842f2975d208d5a56bcf87b92e2257ec8ff8453117245cc466806b089a115c2218f612d2a5bdc272858b119652c4a96911511865c642b88f5d0fd64714b8954b1917207442c584e50f7201ac148886d10d252c482a87eb11ae5e34a4a92ef217a46046d288c325ce3cc40249492a5df3c9c1ac82631e1e4c5c41d91b322795e363dc88690fd6162c272819511864f1c798877922795a568ff979f0f725c4443485ad02be0734a5981952d2a230abcfd7112bf647fc22988b922e62334035844d08ae110c7b0979f1222042c467978d22ba5be446581d1046254e4977903b1c1e0b948fb96811e1e5c5c79395330092551a8fbd1ff2e225e7c8fb96f911960b942268453117224448b988cd1ec25e348ae823100d607449778d9b2bf646dc08681071a3e3f648dd8d571a8a235c8e590911f8e3cecbb6834322d6375c9e2576d91ae45cc466845311725be44659539061e40ec118806b03a238e49778c1f089a24447b0915d09ca2b9422b8443119e5c240858a3919a204340838a6f2c7e07040ae9007162a2f6c197957f2eda47ecb20887128ba16ac3f597692e0e2d9cb808b7f2cb15be6085959d2df15e36b88845708864dd4bcf80e52bf647dc8ff810d020e2444b8888d709ca45cc46684531ec25e34b1f815d200e5bc4abf886928da15443f5976b278d5bc627288b9119a01ac81d87bf0f5e48d4a7395331196098c0e8823124f2012485e91eba6be375c8f5546dac7e1394abf886910da3c243f591fb2ed651b2bc6d4b323c6161cba39525207624ac436978d22d547de8ff979f02162444b8895fb22e6233422988b9089a3d840af8fdb23ee45747ed96f11186161ca9256f185ce057c06680d32de24154434903b2e8d5bc6467950f2a6e5bc446551f785ce45cc466845708865d1c9ba903b11ae21a443691f72f4616ac3f5883f107a407cb06579fabf6114c45c9173119a01ac22684571ec25e7ca9692f51186165cb8c87eb1d8a20dc30c8f4f2b6a2014284919f0bb93b16afd91ff2f3e3b14b8888d71ec2113422988b922e6233403591152a5a230cb8c84e5273658fc80395c120761ebca9c94e111955706b1f87eb2afe4f1c8e2976aaf3f5c4422b844326ea5e7aa58cf6710da230ca58819522755e7e76288d722e6233427297112bf647fc2268f61273658fc803979f261a065446185971e625c6490590550fd65da4b6895c0af3f58fc46b88cf052206f4a4a96a72a4a230c8c083591be6582c895979f10de37c4b1d539ba96607342c381952a4a230a762d7112bf647fc0af94b3039a065446185872a495c46b8888a7119d5c46b888897119d4f1619193c4ae23113422988b923fe5c444889173119a3d84762915d0886115cafd939b119e573c5bf88ab17b6)) (q (ReplayFast.packedGroup 6 0x2bca7f0cfe115e55d269378af09f873f845785267a4ce3f0a8fed1fd1f853f5e7eb97489fab3f54ba54fcf9f9e5d42855d0ab2ea13f367e69752a14b4294ba94fbb9f763f02abdd57b11855a9eb53930cad134644b44579b824a5e6a907c957241d5eae43a97aaac7358e446755d991325762b5dc5292d7537de6fb88d6ade75bcc45d527b915e49ea90ed21d117d4c1698288baa7273b1c9c9577baef62312bb7d76f11a953d6a7a88beae375c6c45f54dba9b63fcaa6ad4d5118959fe769967eaccf599c46254a78f66529aa9ed53d11a94c8e99188d6ad934154b645405810a5012b4fd1752d3d53b6a7688d49f3341547cc54b59196307ca5a9550a6972dbc576934aa3e31bbc37c8f0eade71c1497e575b9856537460f4fcb9f965d6a951d1390b9614fa93fcc3d24fe5d2c62092a32e92424468f96f2a037235c233919f204a406a93dc8cf0e0a49eaba6d2a32e9142b6856974caf2b308cbca55fd8dde4cb29d4cf6711ad5846b0893a92bf95bc680690fca38332fc66087350e5e236a8becf2b22f9384650f8a211c2211a4787579182164ba2749c7310e5a236c7488e92aa17294ca8597909e8f5d1c9d051a9a3523d1c8e0530588d64ba28c1c571278e460aba7d74f2e9952ee04d94ba9b0f22fc27292f8a40b48146c393051881474e4668c4b23a551fea3f8f0f2ddb287c2408a20a30749848df534b960e5dcaafed74b2eae57f29e1c4712785434e2b885ef25f559de3f092f8a4ef105c2624ef19de2232a8b8ce4f22e15d3e85390aca4f749ec46750a1906621b2baed2b32eb9580e45d8ddd2c053f2646285871f213ebe29a853f1dda5472bacc5872d453efe3c786ff10615b8646790bb04de5b8499d4f35a3fa3cd47df97592742304c7d751ef986a47ba7dccf5921565d447f0939f1f723f0456b8af316164294ba98b79147646a48fe8fbf15de2c1c7e4975b16ea4a2485390ad2e9a22ec9d0920716e24a2c84b90a12e9e577cbac8f35254e4ab493b94c316fd415e26f934522163a0c82b520fabc620fc437520da41a483c7f5551580865452b01c267290549f693e88cea4f71ac4975527d8e024642a5fc8cd189652fcaef53219f723f02778c6b525ae3bc4990894125c5474ea1f95deade75bcc61c91d324fa3f1cbab937d239649ec6ac945b2c053ebe7d79796abbb230c46b95dd2ced580e958960325215dc6bb88fbeaf0b4a9c57692ad160e5dcc5b74fafad564162904ca1f1442027c904556faade22e2868c7f5269d54660cc952ea7273c242f28e911cfa21f49c957ab90fa50d288bd11711a94e4e3128f9f272618a2b8bc8d7232b40948ca515d829e3c429bac8cf204a50d2b3cd0bd1e424fea98ac36126295a6e3e1969aa993155c57e519591ae46549ad88352973201c7874f55918a066c9875639888e117cadad02528695b8e46b83992c55455e45d803d01324bfaab5d1d12689517e193832928bd5106133826d2301577673495dca413287c510947f241251027afd1071e425c22baed1fd2eb936a66d48f0cad6f3854b5b566facde15d27a8d2d31ea147fe2c390e6ad57481c9d1575da0b23efc76193a2a6cb3f047dc8fbb14de532c95955a7a4fe5d2a8eac2e72edd5d1e8fe8fbeaa131df49268534a907520c45d51739ec211348b988cd08a622e403595092e8e502446791d511aa0a5488a940306221f84a9c88cb11461e3c89a5747a3aa23543f097470886115c46787052ef24142ba3d1d511aa228c4675509a3aa235422988b922e62334a849747052a0c44a9c87e12b4e232aba3d1d511aa1f84a8484570886233c382977920a1542646291d5114a23528ead1d52a125d1c9b284530886115c22691732eba5aac46b88cd1ec222e4ab796f9119647fc14a806b119e409490b8f5f2ad64fec8ab86ef07623c3ca9e88352dc5542622184572e8e4d94bae91d523fe485c46788d7204a3d7c9fd86ef1e1e5a0441a9508ae67011c7b551d5ae8e47fc0d188c1033e3d842269173119a114c45c96ab119e4d9490b845708864754b9995b51e1e58e43779338a3ab5d1c8ff975d26ca115c0cf88c3034623042cb87b923a95aaebae936523fe5d1c0cd891b11861ee4b558f6711ad5aaebae97470f7247fc48d88c326ca485c22b81a31182165c2c584e52e325aac2b887eb238a3d54ac794b920165324173960aaebb4d94ba38453117245cc2268f612eba59e446682952ade0c44a9c96f9119559e6b3c88d726ca115c2219374aebb59e4ba388d703364d9422b844326e959e6ba391ff033e230c0d188c10b2e4d9490b8453117245cc466806b089a115c2218f612cf2233cbae911522ba042c0da8ff92c7240b4b8b97ab09ca5be428e88cb200e074402495192b2245aabaed6792e8e47fc0cf88c3034623042cb936522e6233422b82952eba06d4b7c88cb29d640ec8ead1d510d95d76ba391ff033e230c0d188c10b2e4d9490b9173119a113422b84431ec252547fc8f0f205a5d749f184fd288d59e6467974723fe066c0cf88c3034623042cb936508ae5c6482a950f2cf2467c7d39338a6cb5d1c8ff8453117245cc466806b089a115c2218f6126ca0a54a048311222a4574a9c810b119e232c868889711ad4346aba819f1186068c4608597119e485c42c95b521a24d347d7971709521adc35583eb2ae14d96ba391ff242e) (q (ReplayFast.packedGroup 6 0x543c97492fd1cf2391443393792afe4bac99c8e531d223a649234e45917e22ec871917309ca473446788bf117645cc4559541119658fcb4391e3237a09a482a87e11be618e4b0595a111864604a8792e90fda06f480a91d10b7a44949b78e45118247ecbb4835f2b7e5a6c46b907d119a5a546dc961aa1c722ec45f90e3119e45cc45584e50b0e4ddc8cd96e6a77b232c02381d127e1438e45f88cf117622ac87188d50fc21c1481550e3917622fc8b99153117622fc8f188cf1156161c31c937721c6230430188c3032a5b9a871c8bf2b7a568cb055695919a22fc45d917325fa54cc7e082632cf149ee9748e6f27f5550645d87012a8154be3f088d505ce5df2a86c8d527621c04a869372a337066c0cc88c325f2466c4338570adef0ccc80a8ff2a20b230cb2a965111ae402cb0092bd22093d1e95693a51702481c8db8f46a99330d4bc15087824a0c3c843550ba73e4e0cb76950aae4f351479b54dd97522c5446193dd273e4acc7dd97492e962ddc84990a7215a232c8fe8aed161a42945b9929d212e5dfca6e8c1d2e8e4e14bb98b6f255a4a9c8678c13184e310c7de8fad24d63ea490297252e4e532457f5785a19e2b5cbc254d18b3e5342983d307010a0a44a965307a60e460403e913aa22f16a42dd853cad47145c9a356c5871e0ef27efc8bf09ca22fc45487b91fbe23543f096c50b1e21cc2b885ef26895b1645f8fdf11aa5b14b5194030f163dd2b51c7b90b1e5a8c2b588bf1fbe23543f084b925f15a8e45488bf1fbe23543f087b911865a8c2c788cf25aa445c46596f7232a4454a978295119a49ec45d96951be95a8e45f8fdf11aa1f847b092f8ad8b163c4548fe2a32b3d6c2b550f9a1f24652a5dd4bb11813f7e2c788a9117e3f7cb6296a3117645cc8a956c59fbe22fcb6288bb28d6438c27293bd2dee1ee42c788a9221640c48f392392ea2232c8c4804311723f9488a949908b249da7f2c7b90b1e3d6c2b556c5917e13947ef917325f1438eb7b88a9119e438cb62917502be07329dec8cf27624ef445d826f1f6e232a9dec8bf09ca3f7c8b992f8ad2f43ac2624fdf917e13947ef9697117e1ee42c785710fc21fac82a88a9277a22ec4678fe525ae560c46553bd9fbe5a5c45f858f277a439c46553bd917e4ef417391bcad2f5a5c45d826f21763edc4655697917e1ee42c7857111525b14748969722e615ac93e88cb04de4bf49748e5f1c924ff47e2527d915249f27efc58f11523f8a96bd4a90f1a4b5a7f2c2e723795bdeb7b87b90b1e22a445f8fe511aa1f84272945d118622fc97c85711eba45cc2a88fdf117551760cc88689fcb5bdc7f288bb217609bc7db88caa5af4af496b4fe58f72163c45488bf22e613942b888cf21c65b140ca91cd0bbe230ab7bc8bf2dee23543f08fe51152517445d946b249622ec46a84e5249240c4885524b917651ac885804b1196445c467545d917e5bdc46a87e10f7222a4a2e88ceadef5bdc45d88bf24963f943dc858f2c925d7c8188e1f28d6442a70fc8bf09ca1fac87393c72a12232ab24c8a911860654b2456f7a49622fcb7b88cb22e6139497c90e7a0aa1f841729372a497492c46582ef1fca22fc87388bb1c3e46f4a3550e7a1ce492c46582ef117e3e4482a87e12429439e461819521c6233a925c8bf05ce46f492587b9115251744674f91917e45cc3dc858f11523e440cd88712686178c31c4f919f225ddc895545d917e45cc871819b032a5b14438945d1185492e467858f117e3f9445d924b117213cc87388cd0f72529c454907305ce46f4a358e1f263a3bc4460903f118606644344ef18ad63d6c45f94fd0136024c85e952d11863d749e387771de21f74aeb90f92b3d3f962c788a912223f928ded0550fc24d727dbc8a9119e1ad49755657ab42595a9becd5b26f9524e8e888c2ae471c1446a88a51eea46cc9d751138e461c7c7f581ab11ad3abea0a90189fbf42ec7ef505791aa1f8473592f91176415cb6b95e31076406492a910aadaf23543f08f7520a248eca0890192dae3abc88952ef9176235482b901924aa442a82bd057117551762f19342ae4322ec025910aa3130ed44344f959c4a37b47ca56958f16495291cc78d24713f667d7856a9e6f3cdc7ec527fa4fe3f628e5d1cb1fb14abe9578fd8af3f170cb3f901eae233d24788549b96165d52ae1cad724dd59ce13396729f4722c40af88c4ab8b2bfc57e95c522b958c6af68e4ca7034ec49c05225a44a232aa9cc8cd062254e27c8d5a11f21497e45d925f11a93abe7578f38aa2b54544664df99bf237fcb185269a52249a2a9ac29506220ef26d2cfeb1c5a4c9a7e9cfe30c72485c7e956cba01a4382afdc5871fc545ee8bd8ff29de3232c3bb8ef09e6f3cdc46b5551867e4c4a7e0c3ef07f222e4a9c88caaea74b7499c5703ae062352ba8d1b30f164d727e9c10b03993c0678088d4a343230446a8361234244aa992c91d26494dde9bb88c4aa9f5e1caa78fd2a6ef161c9bb4fcfa0ca232ababc8cd051603f29c0d00d25d54ec69d893809e434b74790904aa51b49e446656d7a01a5b5a815c8d510d244d481d902aa20f3c3488391d2a0eb41d47865515aa2a22e2901d055236620749894fd19fa2480a947cfd1251d49b6936928c9fa73f4cbab4f599eb23f3abaad7551f9d42ae7ac90aaae975d54855526fa4de) (ReplayFast.packedGroup 6 0x4ebca2c87c3119a01ac45c948b2c5a3eba9d7c8c1275e230c46785871156438cbac95bd1fc54ebe302961f1eb6233c4558587117e13942b592731fc5587e87188cf11565d642c388bf09ca23048ba96df284e587c8d982e505ce479c465924d04da0dc4b4e93af2eae382c46153afa1c6233c45597591182161c9d788c32b7a3f8a9d7c8bf2dbe139446788ab0b0e3f8c9d79344ac3f438c46788ab2eb2161c45f84e5118245d4b6f942728ce587cb1788c32b720d841ad88d71c12442c98e90311b3a051484491e72a5a3f8c0de815d01fa43a40699181119a50146e5834d207621a2a02d40529ca232a704c8bf09ca55ac87188cf11565d642c3917504de232c704963925f1382645f84e51182509ca969519211221a4b6792ff20fa1efc9a281452aba544aadcd0e3119e22acbac8587118222fcb6f942728ce5d5c885931d22564224b52952d299a22e2babd0e3119e22acbac8587117e1394a1393b104de09b4a2088cb2d3a3f8c83281bd2ead58beb0f90e3119e22acbac8587117e139446091752dbe509ca3395a11c165a7413691af22160e248188145069e14fc8f393450f0a51d47c24e0b8c0a568446788ab1c163f8c0de8e0101f9587e87188cf11565d642c388c12c3e230cade8fe2a113026c0499089217a58bab0fd0e3119e22acbac8587117e13948ba96df284e519c7ef95a10c0a235cb0f88cd20660c64adc910b071244acb5288b91c123f8c9d795649c131394460920d29060d3ca7a93452ec2511c2d1877b2d6156e62c388ab276209bc4658fe32d1249cc434569d91824b3c89b9344ac3f473c3e1961e9f9f4ec41378fcea84f22fc7b09426adbf233c45596df2c7e18e445f84e5119e22acb6f93ed2c7e1facb4e91b305ca0b9c29a88cb2b72183488b913d0f5e473470496f706e24dfa704d1fb244e21b2adcd0e32d3a0b9446596df2c7e22fc27282e7236614d41f888b901060fdc818853d1d2a1facadc833305ba233c455901527da519c4608e0928ea442c97f88c3276209b41b89441259e3e0cb7191770c2657645b3913b29ba06f45ec569d917e139446788ab2dbe4fb4b1f87e10fd64154871969d11864c547b091571fc658b40de95831c86232ca2094ab1f923bfc25c913aa2af22fc98a8f6121c65a7446188cf11565b7c9f6963f0fc24154a3388c126e6582c9d8826f2882402c1ad88cb11ae57648ab913b037a3f8a8abc8d71ec222fc272963f0fda3d6ca2c87c310b6233403588b908920fc48128faf233a4cec0a2915720da4bfc04b945ea62b22fc87184e5119e22acb6f963f0fc2415498a962d2b06232ca5485bb239959e61f68f50a62b22fc871969d1186139446788ab2dbe40549f6963f0fc21fb43f5905511824dcc98a91772c164ec4137944106b6232c46b8fe32c5a41940de94a9119a4494b3c91111eb65164adc877d2a39444646080fd015244449c0907d1c1a457ca3a4e098fd65684302965127ee3fcc13682671c124b3c786908f25a251d429b56dfa1c6233c45588bf09ca161cbac86391fc645d40e6819511865b7ca9f93af24e647342b584b92d0d537681882e511960b748ba88bf0fc21fac82a88c117024b44885925f25fe09b41b892cf241a53a4a6e55b99196161c45f91e707e222e47ad95b8a9bb233ca2d910b19a25104a618fdf05ce2b941728a3b1156347ca9690bd29ba233495788852dc13f26a5587af2c39537653788bf0fc235143f5952d22760eec6ab8fc71e765374a4b87af21415a1e82a90e3117e1f8446788ab11863d84b438fc92b06232cbac946724be16acb3f858709ca1fac46095dd23660b9c8f3853d220a40c4968958f276209b41b892ff1e1a027479494a524e656cc90654a58b5659fc46187ed0fd620dc93a9223294a3bdc7879025265957762d587ed1156582cbb4900b2bb95a1e87188cf11565d642c388bf09ca519c8ba969d2b42180c302968723660b9417388c111ae232c8f39655232640c413688b92a3e48347ad806b2b6e15aab43c8c10b0e13943f591752d3a56847c191b305ce0b74a3a853ca9ef53dc46d525b907a20fc92d51058b5616b43f5910526fe14e29bbd00b0b42165c7c39614a8cf22fc8b99153119e519c38088cb05ca4ec48de88bea8cf22fc8f19467117e45cc8a95467919e22fc8b990e3115641543f687e128ce4ddcb1f962d2d0e18e472181bd2b061394b4e80b71196230c1fc96fb2952510424988cd1d2a393c73c949525d64ce435590292d2d4dde45f90e328ce233c455858726ee18e4b4e95ab2dcd519e05e91bcad3b5684b0550e3917e22ec8b988cf21c6235438287e121825a7429492f8a1c722fc45d917321c6454a9d7c6050bbe39169398570ad3f076c46550e3919e438c45d90552a1d438e7ef88cf117e22ec8b9954111960b943f090551156438cb4f93ed0b0e4ddc31c8911237a582c6f982692b423914a9593af06860c1418683a71c5a519c7884e45917e22ec8b98e45239a233c45f88bb22e6550446590e311564ddc7ef82e5237a09a43f090551be6161c31c960b2b42230c8c0900b12224ba43f6969f27da474473785bd24ba4dbc46091fb2ed256fcb4d88d720fa233481296951b7240d48ce4e4589ca22fa871c8bb117e45cc871918d11a9438e45f88bb22e6454c45d88bf21c6233cb1f968709ca22ac31c917320aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x481478994972f0a566ababc8bd083e4c22820d055106241043fa87f706f20d3478788c11e52520a9d7cec91d9e4122a34d46914a94bc646786391fc650d497591911cfa1aac29a853d1c963a548718d8d917a43ac9845511a4e621a2b37c8cd0f6259baa1cd43911ad391e4668e472a223634978822d046623629efc5a11f693e6652a941f14a54b960ee808925c95e5660a8c0d18565e528b1d1631f3151060ee930381123c92b91cc29184e5a0c60652fb919e22fc45e94350e3e4094393907f28424bea844c8cf117a1abc20f923ea32b22f445f9375088e4bec73992de9f4352147d051ff85120ef29d9c8d504ce4ecab35d66b1185511618b9444a3234644b6d92ea9f9f3edcb6d92eaa3930e341ed4f359186532caff8f34ad5b0c44b5650639182418c8e488a3119d362e6c590b0a0c7418c17388d4ace30a3c78650639146233a8e4d1c911a9566e4658c1d2bca592abb8d39f26425d2458590a515ae2bb4583977316ea4a749458b7f16e2481ca6197709e6b2e9c9cf93212e92526c58590a516f22b5c5768b072ee62dd494490a7215a4a54854926b16de4a2c84b977f182e4a04bad88c11702530ca0d92b31e694f4e9e98ffd2b363b54831543ba8762302bd2d059254a5e92717c8bb081e5a2c717549faa4e527a8ecc8d50e0a40aabacd75911795b7e46a91352ebb590c91d54b5a7064c84ba48b0b214a2dcc94e90972efe2b5c5768b072ee62dbc95692a7219e304c8558b772126429c8568fbd215249ac60b92812eb64814a5a979721da5d72b6bcea12aed5d6690c930aa8d351a45294edd9dda15ac2b98eff1dba486a992d32526dd415e46092c72e5d3f7e78e9381119d5126a2488c2a3ab22f47518ea7088255da9d2d39f2642570ca4d8b7716162b5c959974715de2c1c7e68b732512429c8568fbd250e49acbb98b6f2516425cbbf8c1725025d6c9389207274a4a9c8678c132f2e41649d1954516fe4754572567bacf622e2a4fd1b9293d57263e1841f0add4bbe46192191e1e20fc9b051d1a86a232a7d7d7292565549e2a99526aeb7305cbad51a3abca468c465572fae5e2302a9cc4e5117d58b645f84ef246552b625a84b0a39f22eca94c8d505de54a28c4d05523113fdeb6c93569ec71dec4188f630fe649cab90ceb31d7e4ba2780c5df0bde46aa9ddc8d504ce4eea6fbc8d71e6e3d7cbcb5017a01a1ad41a0545d85ce472280ad151281555561f7804911713ab696d8ead2aa93d4682a92f8aee35dc49d05333960e5d1c5775741811a5d02a33d05522a54df6812911b1ffd5cd645c81252e6945768dc915ca3f347e49be570fae1e21a2871d0e3117e519c46a87e128d64ccc46788ab1ea240549f688bf09ca23543f094632c7e5c6497c94151cd64d1446194470b3a5164a2e886910e647ecb2e856b0ae2460c25c8f09202e053c79595192bc620d46fb5333917e519c46a87e126664be48b9934521c651ac46788ab1ea240549f6963711963c040a097211fee589ca054f01917e519c46a87e1119e22acb1b88cb1ea24fb480a933321c658fca358f010f0a1dec8e788cd04624d14a56962d052a0c44a9c95231172433488a8faf28b158b6a3388d5117e233c45590e31ea258fc3f0946b27da58dc4658f010ef61e1499992f922e64d1480a962d11864744b67886f25de47ec13295c89f5f5aec7d754ada8ce233c7a881bd2c7e41ac46a51cfa68a58fc45f91cf0f8647eca5688c328ba47448c1533389ca22faae4c26b24b93d467a888bf28ce23543f095c9268a166499988cf11563f7cb1b94630b0e232ca23823110d20c44a30923b20ad572627288bea66722fca3388d50fc23d4446788ab119a413499995c921c65d64b6b96df23b259c282bd6a90c7157260cc95c8adaf22fca3388d50fc2233c45596371196438cbac8587266623348e7946b1ea2505497c8e6b22e65b5c9d89056a667139445f569fa3625a7c9994f51917e519c46a87e121c6233c4558fdf2c6e509c46585872eb23d4446682311e0246cc91d8f1d062221a2780c8d50fc243047808fce9ea322fc7a888c1119e22ac2c390e32eb21394a3388d50fc258dc46594271fbe1f0c82691ff21d2475ca2e88b9232a4764a21951907724224132972326053d4646190e3117e519c46a87e128d6233c45596370b0e5d644658f51119a08c4a20917327be0c4491d90c11f9f49549d8910aa7bf22fca3388cf1156161c27288d50fc253d4735920f27bd510627288d50fc24be29efc4e511aa1f847b193df288e4f1a7a8c8bf09ca23543f091cf0f86564ab16d5cd295a1ebc438561f90661eb490956dfa0760ee4b635467919e22aca3385870c714b6613792d8a8cf438c46788ab2eb2519c7ad88bf21c65b7ca1388cf115613942c3961f28b21f0c466806b1172522cb168faeac3f22fc272858728ce3d6cb6f90e3284e587c77f91d70f7e40ec7ef87c3119a53ac465806b1172522ca0a8f509fa747ec7e95467a1c6233c455975928cd3f4e913886ea8cf587c30188c3117e438cb6f942728ce13942c38fd32882442c81881450a7e16ec9a254418b0e22fc27290e3284e233c455826f2882232c7f1962d1f9e06f4a5488cd01fa142427e8295288e21a27e9c5872c3e180c46190e3119e22ac7f181951fa5587e45f90e32dbe509c46788ab09ca161cbac961f1eb6) (ReplayFast.packedGroup 6 0x5b1c467544b8f5e1efca255505a0aa3a5cb488f61268a54147698ed12aba522c45c92d9119652a4a12951d0ad5509682a8e9711765a447b0903122160db4afc88bf284a5764b5b555d8a6a14fcaae8edd119655b492d550586960d3482a8e9711765a447b08e6b268a22fca258f2f1dfe3d6cab688b925b2232ca5494250a6a46cc3c795051ff2230480a836d06b64c74a4188d702de3ca444c88cf22365994466831128620a24a0392f2accb3bfc7ad8ed7083e1ec4b3291829ff341549a285bb2d4e22ac4675425ad223d8482a8e972ada22e496c88cb06964d1445f937f06da233c80a85bb11565a9a80ad0151181512e45d944b2b1714d429f8eed2b15512ea4590311172442c96c836d119652a4a73944aacfb233c35687dd1d3a4cf27b4d4a90a7a232c8d980491ed13a5e45f917325f1368e6d18f0c9ef309bc7bc55a391ae4c9c9fb838f2b453a6e74d8e96aa17139445f540dac0a3c32a90d3b12a4158e60d1819f2dfd496e96c88b8ae830a4cba056ffa1c62314b7f88bf1182230c92d810b1f6e22ea92dd6ff117e23044618597268a47347b0925b117658e487188c522722354b7f88c1117e41543f5940d242e4c6cb1f87b92a16057cb3e540d917e1fb43f59639119e229c87188c52dfe23044618597281a066c8e687b92cfe3ecc80f902ca81b22fc3f5905524b622ecb1c913911aa438c46296ff11824c3cb1f940d02be1ea4b3e540d917e2304461859721c644e49879639261a1fb482a925b119e229caa8900b23c250341e0948d10ba42049109029284a3c3c7fc8ecd213e4bdca4a913b22425ea2a12d1e1119e59b475c94252da64cea92dd6ff117e23047db88c2aa17230c76b93c69f6f45cc90e5639917e230489c90e3118a2f6cb7f88c30b2e58e4488819b162a355c5b38fb7207e473445d8a3b20aa1fac3f695832a16232c92d931b2c7e057ca5494ab0a121ebc9e3525b91aa4154ac187ed0fd6230caff88c11a8a165c5d38b7f242e59fc92d901f20424d348408f4f2af640b480588050a923b24537931311ae472c660932105ce3f1c5728cd12f0958e645f88c121c62314b7f88c30b2e58e4987810b117645cc8e654e5918a4c3c085925111760fe4a725565a1c6231481d87c32bd62334a7588cb2df24c3ab1cc8bf118244e487188c52dfe230cb1f815f2c721ebc3df94e7203e232cab288bb02164434aa15565917e45cc90e5639a1c623140af963f117e230489c96ff118655fc2a8963920aa53844659583117645cc90e5639adfe230c45f88c10b2e4d1289cd6ff117e230446185970fc24d12b7fc4e5117d5a8e45d88c1233e5a34b5193b12dfd5a8eb519138a9cb22fc08592fd22e622ea82dcacd20b62b3aa02ced51db6525a6ceced11dae525ab91cc132e454436805910ca2430a5489088ce9ef33de44654fb79f6e22fab07cea12c1d38268fd886eab73139445f55f9890e22ec9d88f612bf1580e87184c11179391e41b8311207621b27cfc8cf11ae1ccc1535145918645147cf4f9d9172232c0ed8f9ca4b7496c4604e939d26235a7dbd1731f6d400680088be9c7738ec723537da6fa233aa83c78b2a0d4c1e98388bcaf3f1734bcf52e5a5ca22e2a68d4d1117d5436382950caa33546445e5179a2f22352b9bc7052e6d54962c39524a64b4c9446155fbabf62312843c2e1210d37866f09602a3b3139445f5043a08622fab13d3b12c4d477eaf591de9fef139445f5115a1c64c229b2d38326c9583e752960ea84f23541378e42ac3b22fc27292f90ad65874a1384b922295b668db95c2a7b3485c30293189c7b38f49ec5595a1c622fc0ca95949b770654a694e2da7064c8456b8aed160e4e1457e97470302294c959570fa7624feaa5cc8bb119e1c14b42560fac1e3e6445e53e39182485c9f1819f285a4d44a5c88d69f6f065446184e5243948c690b819f246145ce2269172a70322fcb8692f922e745cc45e50bba26a4ec69d888cea8531f6478e54138b8244e2999d29d25162e045b791b726665dca96cd2d91175493ea9e92531196493cb47534ba3fa4d2c7a3568997022dfcb948f4aac9f235c9b4932706ae593a96fc4e5117d5aceb5990809b3f23045c094c327464a5c7614da39b46367abbbc5872eee4b7c31c5777aeee463446a57778b0e5ddc7f192df9156233abbbc8bf09ca5ddc87192df117e5b0c46691cd2d1253e445c568985ce057c467862f259656b446793572d1250d48b28e730dea504a96fd2df20aa3dfa96fd1752eee438c9d688cd0c5e057c45e82e70b0e233c98492df082e22e402092cb210e50a49ae8df3262642ec13693812b423f3c7db8f1d11860c1cb87903310da54e445f91670fd638b48fd85712e8a3c44a4f8dbb029150a646794290dfe5c3c3f088beaeef22ec87188bd2eee415495d5777919e22fcbbb96d91176438c45e88ab2e6e4aec3f69684adb322ec87188bd089a22fabbbc8bb21c622f495d977710c622ecb6c8705119d5b6645d90e3117a5b649748ff726721f7c8145777919e22ec38285872eee2294975900d23b21f8445f51d982be22ec434916923b20b9c78e50a1a88e428478956bfad7e2332b17d00f20fd576687195d91179382e82c8fab29962ea2ac3c8bd083e561abc2cc1d1f7a3eb4935974929362ddc84990a7215a3ea458590a516e64a7484b977f2eb6)) (q (ReplayFast.packedGroup 6 0x55ba897d0e3118a22fc8b988bb021652cc98792172c72067496388d724ea488c777912f119e36343f69024a25f3b6446a9019225d508687188c52dfe065445f942123b245cc45d810b2619476687188c523b2042ca1096ff032a491a8ecc8bf23b223542729676a3b32304b7f88bb117e508487188c5032a476474b921d239a1faca4985990f72559487188c52dfe06547ed88c1117e40ecb1f815d0f86058480388cd0f5e511ca739235227a3cb44658fc12a660fbcaaa8eeb046249e414888f70516098c45c918124ba4ed478681d126de4b9c9af90671b2a36840068dd71f2e23649c781071e360aac1e18f9ea843438c46296ff032a230445f9639203a235c46a94212c5a057c987810b1176476445f88cf112e3a5c91b96910fda5cdc9fd562d917e5bfc87188c5203a23543dc9421032a230491591d92c5a4be4b48886110b65bac45d956511aa438c4629639242e22fcb1f90072626477ca2393b723555bae87188c52dfe065446088bf0216560c98788cb2c7e1ebca735421a1c62314b7f8195118222fc7b091731176042c987963f02be1f0c27287bf0f5e2334a3cd23529ce522c8384d8da1c623140ca88c303363ac46c6904528f249ca6c6d0e3118a066c4344eb189ca22fa73ec395062247fa9fbc8d70e5a3bba978d00b06b64d3aa1cd339205e3d5a9d7d3af287138be462819f263147767e695ff160d391e80b88971c8d465646185970c324202aeccaef236e5d1aa1ed13726853e1e45d91732a814ad695a85971f0d3c5e2d09342a273233c35790e0ac3b15ac77090789eab58fc2c3931a9dc73b8c46056178336042c9234e1391ae3864709819f071e39327fbc4dd1eb95e96855939f26424acc8fe926f161642945bc929715de2c1cbb98b752512429c8569295215249ac9d0920716e24a2c84b977f182e4a04bad934b2f4a5c8694b93a1240e4e8caa291b71701382e7a597472742481c9d18e0aa7a342e49e89130aacf2354721931327620d6cab35403a3660b9489a5595ab2a042c45f88bb22e6500c99c88732e423b1c7fb9616ab2b21a40cd8ff72b2a233414a8e9711763d54b1f961cab2b3a5c45d8f552c7e43a445f84e52b2a3a5c45d5595917a22fc272963f0216565408588c322723c5ca1e92469e2f066c78b4f558216438caca931b1eaa44e49638870a48f491c0e6543da58e21cab3bd677117d548687188bd117622fc95d84e50fc223548f19520a1cb057ca3053bf919e1bfc9df90e51f255a9e46a835b22964ad2a25c19b2c724c32a28c3f923cd46367bc92eaa48f542c9864e91919e4154a8754938b46524aa85d50b036e07040de963f02be22fc748924711aa463445d87e11d2d463646a88bf21c61f848c688bd1d2e4d147358f6108be5144a25910b2d4e50f49d8962711964ce482895d9119e09ac82585bf11ae3fac1c6969ca43715cc77f921aa48f3a440af950b036e07040de963f248e0ccc19d90e3236614d429e88bf232a235c45e82e5119646cc29a83f70a7a22fc46796a723ba4ec41b893391c5e4bc49fb8e7d088e3ac482551dd917e4dfc97c91dd2399465617288cb1c9646ccb5386110c2646549bf91851b1946569d895d925e1491e748950b248e438ca905247ac7e542c748924711ae438c45f9195237a1fb49d895d927f650848e65195917a43a446688bf25f2433422f88b9232a4b2aa90c8bf117639c474b5247a48e3a44a90950b036e07040de90e311865bac45f88bd2a4a4be474b93451cd643348218f6108be22e446092d906b6232c4678389262644dc7df826d286a3af4a38552591865a9cad0960aadd722fc45d90e322e65a9c8e685e126ad491e74888bf2a16491c45d90e31d2e39c645d9173237a1fb49d89684a48f3a4445f952102be542c0db81c1037a58fc92390e3117a43a44668e710f5e1efca7c88b9259652a4a558f6f11825cbcbb4956a9ce343a44668571243e22e4965886910da5da47385247a48e0e3cb75835b1182549487188bcaa4b22fc80183bd21c643a4466828f05123c34b53952529f245fc45c92cb295213f428485bb288e4d142b8855929c15bae1c49313276209bc465878f0a6a0fdcb5396eb21c638ba923c26706b20e22748c8ab119d38bea5496a71d2a233c2b98edd1c965a9c975930b1cea1aac72c88da9dbb14d476e853e9cfb438c45e8417117243a44668413081e4bac99c8e7d1d3238bc74888db248e4b2ca5483ed1eee553443956eba1c622f420b88b921d22334209840f25d64ce473e8e991c5e3a4446d924725961e3cb754e919d22184472252479176236c92391710a7d38be20b88b90826103c30491b51c5e52a49654e818a7a3a0489f5521aa4258fc0de81c1036e542c0af816102ba541446a905521c60ed41d888a5117a43a44669643287a232c11895231fb24454afc91352d764d12a1ed637119d590eb1f81bd038206dca85815f02c20574a8288d51ec24632a90d63f037a07040db950b02be05840ae950520aa4e0487188bd21d2233446a88bb28a254847b0918caa43438c46a88a520aa442c97f93b11bd25484b53933920a2590c4418ebd10d25b3c43788d7287a40ecb1a950725ba389caf45451a062510ca288fd8a89722ec87188bd11aa22948c68e6b2486117c45c944322164ec4bbc9050aa0b4154b4888bf1d2e4d147b095052896) (ReplayFast.packedGroup 6 0x438c4628f672dfe0654b1f924d261d50b646a82e5242e50b446788d7112e5c5c81290f520920d0c805900d262e4ec499d524dac7e3fd28d1d75b240a233462493c12bbe3104867974d254e49b49568cd716de4a84bb995a7160e30f457f8afd27e6309c0a6815123463042a6bcb1521493fd67b388c1117e438c462810b1176233c3f088d50fda4154911950f11ae3fd444b93fa9b7747ec1c7886ca1f3229c87c88d69ecf22fc3f088d521c623147b38dbb29ae5da40858f63119d36ee46b8dbb112e233a6ddc8cf21c6231445f87e111aa41546dd810b249a3d8c989524da49a235c87188c51b7622fc41b88c30fc2235496391fb06c2042c45d91731ece13947b191bd2df2232c8bb826924b9493680590e3118a36ec085924d2842399c4629217296622fc45d917326f21394abf8e5325d24bf473c8e4907ea3a4c8ce8e9b1ffd399e80590e3118a36ec08588d7249a22fc3f694212092409482488bf117645cc4628e6725d239241fa9221033a52cc9bc84e52afe394c7494dbb91ae3d9c87188c5117e1f8446a87eb0fda36ec987930d1186485c9638e5523564ddc782960124821524b1f88bf1e263b9c272815f0a79395687188c5117e1f8446a8f67261a4b1c90b930f2c7e36ec46188d70fd64154a10953d2406232c0af84e51fee55fc9e3854f0a86154472a93f724821cc48f44f67a1c623140ca88c3033622fc3f088d528423d9c8d9976911ae20dc467889710d93d9e87188c52842233c7b392c72c72066c90988d69ecf33444678f6721c623140ca88c32bfe2e9c58a819b1aae2d9c48888bf0fc223546a287eb0fda4154a108bdb29663d54bbd84e52afe3d7457291c5227a2e047808897114e235c8e5835b1f8e54f44659005117628eca61826d26ca3d7cbc24f01a1c62f6c4628195174e2d9c58a88c32bfe42ac5bb88bf0fd624447aa94b309ca5deca10957f238a44f45c09093214e42b47de90a924d64f1c6ce8ae51f862c2c8528b73253a425cbbf8c172502150c9bc8e5319a2233c78088cb183a3be480295e520165b5445d8a3b18220fb41fb94c326ca309c8e08ad715da506c86797952aa13c06871977b118a22fc3f088d529661394a10957f12223d547b3819511861fac82a826f05ca54f445d976922e6515478091cc9df3438c5ed88c5032a2e9c5b38b15118657fc8558b77117e1fac3f088d512223d54a5984e52ef65084abf91c5227a2e0484990a7215a3ef4854926b278e36745728fc3161642945b9929d212e5dfc60b92812eb648142a193791ca63d7466888cf1ece066c6ab924d1a8a232c60e90052bca22ec51d8c1129864d946138ad718862bb4a0d90cf181a308c77c83ed07ee4704b09955106b6235c95788371b223f1c7498f3b233a1f2c68f5551a1c623140ca88c30336355c45f87e11a8a4154a1095511e6e20dc9094ef984da33444678d570a763dbc77c962121fe233462593a906b649fca1f8ee29ecf22fc3f09055257e233ca1090e3118a066c46b81951186225c7b3524d917e1f8482a93b1257e235c9268897119d493646788bf21c623143f093b120aa4afc46b9421249a066c0ca8f671185493645f90e3118a41543f594212a1a493445d8ed72b72042ca6994af278e230a926c8bf0fc2235487188c527625b248de87eb20aa5434ad782e51176232cadc810b249a4c34a5792410a75488e4629639296536ee6dd88c4a843438c4629421244644bc45f87bf0f5e1394af595652c2e4be4b4891cd0fda219c42d9493200e233cac188cb2b7a58fc0af94e7295249cc9208f6f1d064c34b97940b214206548058ef3118646742d09024ab7b231445f95bd2966230c90b96390b4249d4a5188d6a00f438c46288bf09ca44bca1092232bd6559497c885b0f8623343dc87af0f7e40ec45d90072b7a52cca7588c3242e58e446594d124ea5674aba83f925a63bd497150079176438c46288bf09ca44bca1092232bd64be43f691cd2c7e401cbb491bd11ae4ec493d55658f8623343dc90e3118a57ac91188bf09ca1ebc3df912f2076042c4888107021a5be446788bb2aca232c7b1963f02be057493c93f9276246f4a99958b0b714fe64668231117622fc97e93f91fda54cc7e088b904c623dc07590bd03a247aa7b1c2e51f0e232a911c8d52c2f22fc3f08d87225f508487188c5117e45cc45d810b0f7e1ebc27295eb225e58fc0af96171186488c46a87e12e324d14ae68f632bf2562a911d0e32842585c46287bf0f5e57ac3e188cd225e05840ae815f2c7e22fc27291731176042c7b0903b28f2488c1ad94d71b1a5da4b2a9203067a09b429a9513290e522c846828b117250c6a18918eac2f231445f91731176042c6dd5223a55e438c5ed8b67118a22fc8b988bb021650843dc8b150f7e1ebca4b95eb0f862334897815f15ca3f0cba58b771f7a58fc2728f6128f22e04849928724d6233c939945b1a3e530c51d88c3174e57fc41b9365214e2c2c56b90ad214a2bb45b9941b253a433c84b977f182e4a0491192170c3e187492396171b1a355c82a87e10fda16acac18d4511963f1ca548ed92a3a3c4c82384ff26c639a472894f72b8e46ccab354f7abf20fdca7b4ed991763b64a4895091b2209b479d948719a2474a911c8c3106e438c46288bf22e622ec0858f61244649d477790250fda117c230886f1b1a))) (q (q (ReplayFast.packedGroup 6 0x361aaddcf6105ba50f498988bf0fc244dc9a1543da0aa50f445f4f9585ba23047ca88d706b656ec05491790712228c82a95109f2b235c16e88c106b602c48bc838911464154a8855bb91ae0b7446095bb2ed222faaddc8c111ae0d6c0d1927305ba3d5c467958510d25b1c451931b262658fc45f921f09ca56eca004f57ab0a21a44b088c123f6447496388d706b63fcc6ed810f0212233cb6388a306463d5c89682dd117e02d405c80ad262642e489b8e271c4a4d0c6dac459280247cc8584f579182235c1ad91fb258e3fcc18c8323021e44746ed8e4d27a23d5c05680a523ca4afc6da90e311820d6caa188bf29f222e400a90b3216237b47ca4db59b6236d482b4f57815602c4a81931aa47b438c91e9584a3c706d41e49032ad630b9c8655515ab0a3d6c20f9514ae135c244674fcb9f9657fc9d051c5a38a22fa96fd2df2d6147168719173275a23348e287e111aa1fb48f196851eae57dc24951c5a1c6161c8f191c520de45ccb22916910d25b3c2b4903b0f7e16e4bbb958b07f2232ca01952b0681386e70d8e1505ce5a4a8f1d3b122e63dfc3f088d523c646f29dcd3b911854716ac29173238a161c27294672eee3fdc86488cd2a425314afb85349fef56148e291e31fee5abc8378341201a4baa7fbcff7276247148b9946723c64d727fbc705119d471646a91c50e0a233a8e2d58520de5abc46a87e12dbd4f5e9d8905505ce207c9ae506fac7e542c8374e6d9ce639b49eb5151a7624154805880f24a559c646092cf27a147fe1de91ff2ce1495646091b327621c1437f88cb05d6495416f853d260245447b0907d29263ed2b7fd0e3119e1ac491f52c9a592232a916d0e326ae22fc91692f91ce6207c3f393fa9eeb23549d8878b1ee93ac6ac28ea71d52426aa25c8cf113a43da919d233117d4b8677292e0a44738bc46b5639a1c629b2ac2d0e3117936066c08dd92b0936369d887052215465e8d891969bf318346fc5595a032544aa00ce2728015bc60219300ad3f3bfc757531d9ec245cc98e5127833e0e3c8935197a32e5a7cb7854219f6e22fa915d63f09ca057ca5456239182165c9a393b121c622f446784a3243240a4b11847f117609bc465933f1ecf1adc35590f0a1c7233c87188c51ece22ec085922b284222fcaca88d51b1a225c46b96392446512c9238f551d62057c9bc886b032a55fca2c91fb11865bfc8e28ff72586434c822835b1ec212e47f995432a0648346f08319119637a49678ee31e1a4b4c9e892d11e563dc26c6d0e31ece22ec462959511aa042c9158d8d261e58fc98688bf22c647ec9639489291a2304a35918902be54d4ac188cd11965934a555189ab2a2354a3590e31ece48ac45d8d8d118a042c98692c72dfe4c3ca1091891ea151ae27288be9ea358fc45d810b28b215ac7a8946b097254b28b1d22b284221ca7cacf951c4a458a7b3d22b117e139474b524d85ce405aacad22b2842438c46288a32b293fd6567813b159948ae9158ff5249a438c4628f672dfe065446088bf0fc24154a108f6122e616b445d810b2b064c3c986925f11964de4b1c94e11eb612e446b93072a32233cb0f88cc9feb438c4628f672dfe06540af8ff5261d48ae92690e3118a3d9cb7f8195118222fc3f088d50fd61fb482a942124565394465923705ca5a8c8de8df304d2233c8c090f929663f6ca5e84e5239952f6a4985a90b2e4dbcabf8559297943e645f87eb0fda438c46292172c7243e2a72c8bf1ece230492690e3118a5bfc0ca87eb0fda5084a7284e502be55fc8e694a92956166c2e085c30b763c24928930d2c7251344675251a4a25e4291bcf67118222fc9158b67249a438c46296ff032a1f8446a87eb0fda4154a1088cb183e0b94ac188bb2d4648dc8e6921d2926476c0b0937902ba057cabf8f5b1ca6406ca2a88cf2e2e235cb81941307ea55541f483ef11725d04118953303a2369c9d8925d23024c141cc9325276a3c34a4f854702a24b9c18788db001a368493c8f1f078623640838f1aae833d9c87188c5203623048db815f15ca415445f87e111aa0b9446b97030fda233cb848f671182438c4629583117646ec51c96ff032a3514ba08d5727ba3cdaa09d4130a7d4f768718bdb17523d9c5bf88c12dfe4f749cf92b31f765b6458a974b16ee424c85390ad15ae2bb458694d716e64a7484b977f2eb63ef47d6926b1f52493445f87eb0fda233462490e914de5d1c9c2979d16de4ab495390cf2e463344b9295df2f2a4fcc9e08f411e1d5c5e45f8f6711824734a4990e320aa1f843f688c52dfe0654b51958311762354172922b249a1faca108897204a5c5cb8192a31b76224c41a88332876467c787913d213a4cb26ddc897100a36ec8c152a3912e22fc8e694931176487487188c5032a5084951888107de22e4ba0886cae2f1fb481288972e2e46642df91170b7a20d44198f0f213a57f2a2ad4551dce48a280dd0e3118a22fc3f090552b0622ec46a82e51ece2304b7f87ed2842485cb1c88d72c16402c4678897289a406c42e93e2a3b722fc87190550fc21fb47b388c511965a8cac188bb118248ac3f591db242e58e446b942d233e3c3c4039351203e20cc467944d91ae225ca2651db9ece438c46296ff032a3fd48ed5741871e5d0492e523789ca22fab51d5831176235417288c11d52166cb519236a49b) (ReplayFast.packedGroup 6 0x475c8e18587259622ac3d794e724e64094a1a51d78f7e470e46788ab119e549c8ba91c51176161c45f91c30fd65d0c46694fd117213942b891d711aa48dc965886d0fda47ecbd58f09286a235c9c98ec71d62538480f911b1e725ddca979439200716ac9a351d7917e1f848e157439c2a5d0cb6151c3919e22fc8e191d71c2a23342c394fd1172400c46581d109ca4d14a4985711eb64aec45d96c725962354458906b269a18e48ba97611186065c9dc83110462447cb6f904f24760a249d896a9244e49549645003919e5b1c91b925fa4be23528e1d1c311aa400c46788b12c6d4a5e94b8b15270a5dcc5b792ad254e433c609979720b24e8c90393a1253236749f94f75ae8e3b0a8e1c8cf1156470a801d0031eea470e91b88689eeb22ac46753bda46e4132801c8cf0b0e2354458886920d622fca7e88b911960bac272856b2006385446693bd1eea439292fc8b12c6d549e2c386389b4746cc9644df9919a38543e192daa0f7026c967914904da0a3c83d5227a2ea4b3c46092271bf2368ab78c26f2de1432e9e790caa46f161c91b88bf20de53f4279886725f148de2c39237117e22e4a93886510ce1f0c8e288cd11764b2c27291891f024d14a01925f0ae63d6c7ca88bf10ce21948e288bb0f8623347c094031ec2161c31c9175231248dc2728e6b268a22e496587af0f721efc42f88cf25f650d446b92732096180c8e18fd3282a16eca7395a3032e59746d292d32afa0b9cb9a8e1b2e8a4a7a92fc7af0f7e219c432903b117e159474292d3119e4bec91f9273249a5bbaa93c587117e549c27290e90ae2233445f905510c61fb43f091c511764b2c92f91690b0e18e48ba918909ca5abc4679435204a412c46b95a3063a568446181972df9568618c917510c6471445d88bf0fc24154ad086032cae5694b05838d04da0b74b3856fd91ae415446196fd071e47fc88e917f118215648ae908729c1497e2c3863922ea22fc8c484e5239a524cbbb8ff70bbe52a473988c30b76065c923925f119e5754a1a5527aa4e22ac46755278b0e48dc45f91c5117613949a290e925f239ac2b896af29262334a0192cb10e6462431c91fb2b2645d4461819727725974a9388cf2e764f3c80b5237ac3e233aa81c8d706b6540aa72c4e521d1587e455934caa335034bd25307a19e592a9a6d63f2a163f8aab8c8d7071e58aa995c8bb229200e4885568995ca4ab4b448f46a1e3232c878916d07da4caaa35c8c30a6a14f4725946b2ae24d3292fc8c1257e0d6c9d89131015a5a12a96c8d7119e447495f872b1ea34ec499c55359eee46149395189918a161c7f1546b9cea3a5446d5309a83e4dbaac2d6c31199382ea7e88beac7358e470595849ecf3d9cac250e3a1c64c22bd2d6392f495c86b1c97209ce3438c7385439a1c650e2aecd6392bb15d5e8719756a69758e49a55469a8d25612b17d62f2b095a168719684a66758e49995231a4625612a5cd0e3297138b6b1c8e2c9b3f58e46cf5587a1c6561aa0fd41f2b094bee87192faa913107cac25003a0065612b56d6ad2b09475687191d4ae1b5c34ac253a5ac724e92ae4d5c92b094d5e8719356aeb3438cbac5449a8925612bb8d6392ee14bbe9779584aaef438cabb4f35ac723cd4ac254b5ab0a58e4a5a566bacd656127cccf992b09422687190889e8f58e47a35747ac725d1a8fed63923f94c86b1c93209f7358e47dc5765ac725d92b19d6332b0955e6abc9584a75b438c9d656c3a1c65b0aa1bd4372b09557eaaf9584a2c7438c98454cda99a56127b8d0e326115a2eb459584ac8f438cb2355cbab965612aedd5db2b094ffe87193fea247448cac25417a82e5612876d0ed2b0942fe85f9584a41b438cabb50d3a1c64c227bbcf772b09523ea479584a997532cac2544fa1c6513aa80d0e32a0153f6a7e9584a9f3438ca7c540fa81e5612a11d0e328455516b1c9544a53358e494c5297ac724a5a7a2d6391e8949c6b1c92709f5758e47d552bba576561291fd0e3247d490e9219584a4b34964ac25219a43256128b6d16d2b09459e8b39584a233438c88c50cda19a5612b57d0032b09435686a9584a1df438c87750f1a1e25612875d0eb2b0943a68749584a147438c851509ba136561283fd07f2b0942168719084aa43104cac250c9881e56127fbd0e326ad519e24b95849ee73dccac25341a1c64d0270ac41f2b0954ae20b9584a807117cac25169888e5612b22c44b2b0941be22c9584abef438c14b4da9893a56127cac4b72b0950f625395849b6b127cac2521f89425612addc4a32b09453e871914ea617438c985542fa1c64c227f4cfe9285d5b5e8718ea52dad389e87184752aed40a63809029092546be02082e71ef25b6a7b5d0e329f13de67bc8f6a9c6b38d40a455d1a63602b489888bf292657429ddd58506b6068c16e88971156229c451912d27764c4c8d790550696389c7108e25117e56ec90f834726360c84191810f021202b405c90b91b6a50f290fd5852b760d6c0d1963f09ca43a4939886b243e51648fd88b926a644747f98f95066a44c49628da8ab770d6c16e8f612b76228c9899055117e139497c55bb9ec20d6c16e95bb2bee09bc465906f26265914bb488beac8b3d849a185c91f7d41be82a8f80abef0d6c16e838920aa22fc27292f8ab773d841ad81a305ba56ec054838920aa)) (q (ReplayFast.packedGroup 6 0x385473f90852eb23b3c76688c32316465c0cb936f1e3a4984bc955cd917e1394b1788d726723ff4b3a900d29f222e4afd88cf0f1e232c3c295cd101a3af47c08e6b247a500c83f904b1eb63854b568f391e523e9cb0f911f119a448c147969cac5f4ce445f88cf0e4e58bc97c91cd1fee1f9c73993faab9b4ce4afd8ffd117e53e445c87850ef6233c3c787e1117e13947c08e6b20a2500c82592cb2c3e23344618e1521865732b0fc8d7033e587a7fecffd2ba95b1e7a992e89ffb1f8445f55d5a57622eab3ad2eb276253e4ac388b91b462332aacd5592ce9506690b819f033a5064aea54cf9c2a4f4aae4d1b32c7e1deca6688b91b46233487495c90f863854a678ffcaa6b475c4624da38f1e368a7ecd097250a2ea49568fcb16dd5e9651d97a4ad93475c98c4e7f9c2a4c2aa1bd217231650da776cfdf11aa14647768e831cfe480c9a24e7f9fbe235474888c106b6235c7768e830a324d1473f851f119e225c7f18fdf11aa3a4428c85230a4e46ccb648fd92a6a39c445f5535aa5622e49d887c3119a225c99c92cb0e6254d273fc51f1cfe3bb67ef88d526b23a4446088cf1dda146429191b3288e5b1c76f920306b6428446b56c791822354434886b2d8e225c8fd88c511ae3fa41ad912b1fe64ec418c88c1112e235c1ad88bf268a572c9dd9014a437486c82654c9962a43a42b893c718963c2c5d494c89d23233c74888bb1fbe149c57291b7291e4c8456b8aed14764d64776851f0a32148c8d9917f2a9a33447e6554d917e3a4445d8fdf11aa147c28c8787246641bc45c92cb21d223327e6c4fd288e46dc80f8fcd20aa21ac78485709f9b351444b8d57114e3cdc46b88d515ca509c9ae8df32626232c60e826d06b643b45bf8fcd2a9a21aa7e6c8ab17b63f0c586975516ce2ddc94a93f3160e3f345b99289250e49ac94e9283215a3ea444b88d7117e1fb49048f5f25665d1c8748571278e312c7858ba923dd45fe9ac8e9111763f7c77684fd288e147c28c85230a4e46cc434886d20aa509caa688ca9d233f7c46a85190a4622fc95d9173239a17047488492a143225c850521b92c221aa9f5c83b10d54d667ef851f0a32148c29393590f0e3b7c95d88bb11aa22fc7c0906f11724b2c4668e151db94d667ef88d526b23bb4293851f0a32148c8d993eb1be64c4c1ad88c109fa407c90d96af1c2a2334a23942ba3ae23149e3942b23ae23149e38571118649848e3838f22fe47faac5d44723054fae8eb88c5069622fc9f5958b1e5e5cfc46081a306b64052b9fd1d7117e4fac7419493118a5cfc2e185c1118642640cb838f288e460aa30d05525754d6646b8eed0a4e147c28c852326b24facac594610ae23c2482a8873112e233aa30ce83288d4d669ac91d7118a3bb446b85270a3e14642919461032e230c82393c71dfa1ebcb684efd91863bf44a78f132b1653447ca9366ada3230c789958b29a23e549b154618a4e3f7c46a91b326ba51849ac88cf11ae509c46593b12da2147c28c8523117e3a54a019169112e4fea74ac8bf119e475c46b91cd25f2524cac5885d1d2a469c95e8efb0ae13a5646793b1118a485c74a85bb220643847fb907d0d5639d428790eaa8c346cc7ef935d2762148cae588bea6b3147c28c85230a4e3b728d3c8d7234e25649ac54cf9e16465a7a5cf4b2566533cbcc4fdf8a3e233c3c285190a46149c4518fdf117e1f849a288732b163c242b84fdf8a3e3f7c28c87850a46149c3d788672b164d127efc8cf11463f7c43787e1117d3f7e28f85230a4e3f7c28c87850f5e562c42d93449fbf4b5445f533190d625744364e9dab7614248da901f208e1a1499a8e9d2661477e28d91df0a4215aa7dbcfb7117d587e1c78feaacdf2334a7384e51c2a59ba9f6c8b901120774973549d81be23626dfcdbf293947165c085c516fd3f2e9c28fca9eeb4e8c8d48f74a17740ec46582eb21ca4b243eb90baaeef5ddc45f51c38f821ec480051d7917e475c8e187b9238a4fb43f088d505ce233c8de961f1fbd5dde279906f25f14fb645f91c5119e4fb48e187c3119a1ee48eb903b0b0e587cbbb8fe328c2496446593b11f9e497a9f6d1c30f8623343dc91d720764fb4bbb88cf28c245a4a0188cb24be493491b973b10dd471645588cea3af475c467514f8ae617b48a751d7917e475c45891c51176161c857953f118654e4a939175277a23346e0934d238640ecab58f6b11725d74916925f2dbe232c9d88da3259244fc16f87bf2a6148b68e288bb259648b4a0192faa77b37048eb88b1269a470c81d8587277a3a026e0d1d70fc222fa740ce151d025044ac350afa3ae22fc27290af0fc24d12857c8d723861efc8eb88b12a4e22fc27290af119a370445c975d0b763a0ca4991752f56565446088b1238a22ecb978f8f24be589c6d19140ab2b161c8eb91c30f5e5652bd5c7e123ad37067b588bea15f139445885871c2a5b0c8578dc11dba16ac91b8e85216a3a02baed1d71162471445d934d238640ec2c3853d2952368c9d8975ca3af475c45d88ab2389475e8eb88d5117e13948e185872f56454cb4891cd29264e4cac188cb29523a0c45587ed2c061ebc8ef885b288e39cca708f6f1de63bdc939972f1c7d4e4e2c388ab1fc55eae2c397ab11563f8a9ccd39909615eae8e197ab0f862332bd5c8d5117e41bc45c940322d2) (q (ReplayFast.packedGroup 6 0x22ec51d92cf04da02649d28fa9228e442c96c8fef2062232c96984e50a694e968eb8bdb162a4154b3a95eb1752230c7548ea12e12583c08788cf19a25e64bba92b9274a5c9a923d247237e44946e48e411b323fdc0be91731176043c8f256b585ba0b5478888d706b6068cb5a557fa3ae55fc46256ffa7e63cacae25039919e1c1475b500f919e226c7508ea9204a56ec7948ea5201e55dc88c943527621c147b088b9119622ec02190389d6f233c44d900e9ffb54ac9a057279aae5c9aaa4c8cf2a9223144559188aa93552445f5727914e228c44b9726aa933a9475095491ffa230aaa4d5491d6e475c0ce819726315526aa48e150f865866b1f856aa5ab475c0ce819726313ade4678eb71aae1f0c96a8d452c32225c4538f36ac33233c3e192d51a8a355c70a8eb72c325bfc79b554989ca22fa9a0d5bb26813ade4678ea51d523adcaa4819d118656ec0d188d710863a84812933525821a3cbac5549a3ae23128b7c04322de552275bd2c11d6e561cb2a56478fc259d2b2ad6551172591c45f565591761f0c4678ea5117e4b5470a942911aa48f4767921310d6235cb2a93b12ae64b2aac3d58723ae2312ac3d1d72b0e230c0cb931902be49bc79a8f612ead49be45f8f6b11713cd65b397571d6e22ec79a88d51e524b0483d96f11196561c461819723ae534c0878109263222fcb07939f264228eca6192b323fa4f9446786af23ae2f6c5d4960f273e4c8451d92b323fa49bc5869755252a535c5bc90a924d62dcc94490a7215a4a04b1f8cd111763a9470a8e7f247a519c99f93b1260240c478c84e51c2a41bc572963f2c1e4acc7548ea12e125e4c2b58eff0f8252aca4b8b812e8e057494e8fd92efe5d6c94b92652f323a1c78f92d31cae14eaac3cea51d423ff2b78d6f111753cd679a88a3119d3cd69608f3511ae22fc8eb8ea11d4a38547fe88c32b0e40ac34993789e6b3cd48eb8ea51d424f4c0cb8ffd11854f4e0af93189e6b3adc45d8a3b25822b947508ea9119e409466891d7117e3cd498c933d0d2a1a4c9bc4f3596ce22fc8eb8bdb1d523a84b848197162a230c70a95bb10864654a0e8f351eaa36749e94eb7917e45ccbab52c1a582475c46252c1a5823b347678e151d6e1f0c8d8886b2662232c82a88d505ca4c4c1ad88d72426233a75bc8bf258256ec8eb88c3032e067498c963f09ca43a2960ce1526154f864628e150f864de498d81a327c24b029a5cae526954f965768aef15ca4f94ba3547389ca161c8f34fcb9f9651ca94cd6052531512e35a944a9d733ae475b9098a653232c1889328a05f475c98c4fa7a8063e9c817925720fd40ae46281971c5d4006af5886aaac3230c2a8883d2ac150a670a930aa09b225c43651e78a7e3bb48f356cf9dda14faa7ccaed16194d9e58590a4a8af409c2729456a2db45b49b35683ac7e057cb7755df8f7644a2b29d7232f2a594caef56b39182165cb5994f0a2173d848b9910a9f5358fc2c39010a5034a047d49683182959d645f88cf2cea53e495d88bb1ed622e443487bf2d9e21bc272904d119a4be49a28e6b2806524cb9d900d285246cc80088d520563deca118953241e402c76790bb11863df498585670a79400645f8f6b1172400495d88bb09ca53e482688cd2a224bec965500190d21ee43df96cf10de4aec45d88bf09ca53e4b3a904d119a505c822901f200222e446192f91cd6518ca0192cb0efa552c806973aaa97505c45c92cb2076552c1a29071221e161c2b39011283a57cca1a55e7a03e0fe4af354f9a3ae2312b3ad63f1fc622fcb3a94f9117159d6a858bdb16ce233c43487b9162a5b3c3df949702be2b947e1974b16ee4134466963f2cea235495d88bb20e22e04849886f24e620dc5d490a7215a3ef4943926b14762304a61938326422b5c5768b0d214a2dcc94e90972efe305c9408e09291a230c716977316de4ab495390cf19a2516c0d881bb2076347c6ab8ddd1f3638426eec8bb02ba05846a288d51bba377c13691332656025ca5f8fe7255e3f1c79d8d1529d20ccc1a78e429fcf23340ee88d504da05740b0835b257e45e46f5833d0666463c6c78fe707b5384646792bb1176413446688690f7259d446a92cb2a162f6c5b38b152d9e1efca4b815f15ca3f0cba58b772c7e41c45c0909310de49cc41b8ba9214e42b47de928724d628ec46094c327064c8456b8aed161a42945b9929d212e5dfc60b92811c1252344618e2d2ee62dbc95692a7219e3344a2d81b1117e139468f8d451aae3844a0186f52686598496694bb1b22474c79d8fc7255e21fc1ad933b1efa53fa8e9d0ed2eb6474ca0692969b23345c6c8887b1d0653fc99d4e11a57659d446a904d119a58fcb6788690f7e057c45d907124e64b2c45f84e525f5581e4019606a0e322fca0b94e720e13e6ea7c88bea7234e441b58f9aa8ff51fc708972b118157d6afa90faa7874f0c9f390eaaceb4aec43487af0f7e59d4b1f8f4d117e3abc272913c9e9b54d446788bb10d23d34a9a88cf1c12542ca4681bb117658fc45f8d87299a1394a018f6122d222e4a218d8d2ef241427a6d04d119a49cc7a688bf1b0e533483f88b90fea3efc965567582be54d27fece152eb157eeafd878b1ffa233c3c788cb0f0a1dec8d988bf09ca53e4b3a88b9201a010cae693b110361bb437b87392846368c9a288cd2926) (ReplayFast.packedGroup 6 0x4c0c7b08089229202947fb8dfb2cd60b7c788566b918606740b2966b1b7205f2981c8c30726552446681d11e523a847529301259e0a3c9e693031e220e7c0b29319231e447c6c78dd31eb647949858dc32611507e6d788d5118606749b996bd032e233ca6a86ff2762552446688cb03a2583c4ab8ea11d52474446b9025267a403487e90771c563ca47a991870212507c98092cf01320a3c9e695ed287a50747ad95151b6638e2af6c8c32bda4db4788814b1c75507e461819d26e6065c75088bf1d4a3d847fb941f224a05a42728fb4a3a355244668daf11aa230c0ce93732d7a065c46794d50dfe232c0e88f291ea6583c9d891870212043c4ab91d71d423a941c78e2f23a23d848a4942f1fee3d6ca0f8ec9224a4db499e81691b8640347da907728a607ac0f3955726a947464619373032e475c717838f0212232c0ce8f53119e55244668f291d423aa498092cf01320a3c9e691d1204a4cf480690fd20ee38ac91f943d283a3d6ca8a8db328f948feaf6936d1e22370c71d51d19196552446693731e52230c0ce81971ea64c04967828f279a0e3c45f8ea11d4a474491f930b201a507c87e912526da36fc0b78ff2a3a3232caa488cd26e63ca4461819d032e3d4c98092cf051e4f341c78f5b2a2a36cca3e54d591864dccb5e8197119e583c8eb8daf11aa22fcaa488cd1e523a847528ea91d6e235c1c794d51c5e043c08491d11ec2546499c92eb209648f4889900d26463d6c8058dc7269e46cc3c788cb03a243f497390671b02417aa8cc8cf1b5e228c46a51d191864dcc6d788d51d6e235c1c78197033a22fc7508ea51fee507c892816909ca3ed27a9c8cf1b5e235445f870529723b244519338ad7b5af46d788d5117e22ec8b98ea1119e52e497488a31ea55af66d788d52d7a22eab07c8c326e6065c0ce8daf11aa22fcb0788bb22e64dd4b7988cea6eb5b3402488caac1f475c46a96a52c7e4c62a3ec8cd119608c471cd0771c7251f2a5cd1731fed4dce6d788d5117e1f84b3a88a3119d36be4618daf26e652e496a88bf2a92233475288cf2e3a583c43693752076159ca75923d23a1583e6d79373118652e496a88cf19a222fc8eb90111ed62c545ed90010fd61f845b3905517523aa475097092c1e3ca444b972711ae5da4a9792bf05ba3d8c57280bd04ce09b47f894c3147654629bac8cf2e3a400445f9549119a3a84754886d207653ac27288cb26ea58c4a9788d6a973475c46255e1abc23ada9b9c8bf118636bc9b994b90fd61f845b390552a6a542c5ed963f175255247548ea12e12583c79488cf19a24894272815f15ca2c54ab895eb112e5c9ca2c94fd11ae22e41ad9769072e4afca9e920305ba0cf419d93cf11963fc46f38f49200a54ecbd255719186489445f87eb1b5e21b43d7957111ae49cc1ad9203227955c646188bf244a36bc43688cf2a9223347548ea1204a233c7b596312ae259ea912c863071e489446b54b9aa6a40041c788d7119e225c912cea11d524fec9ba9224a6e754d4b1f8daf117e13940af9373117e55244668ea11d521f847b588b9119e228c4399631259622ec8b994b8ac631ebc3df9375295649ca9b9c8bf1ed6230c6d79535033a22e44679373200241549618ea11d52409444b9549119a55c445d9375259555c682a950f267140068009674a6e754d445f88c3033a065c9b988d72ae24b0c1ad832106963934b188165287a491a9b9c8972a9223347508ea927f64dd49d888cb25960b9445d946126e536be45f9549119a3ca47678ec71b5e3dac7fb88b91ec245cc45d907b2de2232c42c94349b5f36bc4628587119e22ac7f14daf917e230c41a88d723f636bc70e962b06b63b1c5d48ea91d425c24b0788cf19a2582c71495c52ca2215c455972711462f6ca9e908305ce232c58a8ae51f0e2d9c7b592bb29863d24bd25651acea59449d893389c3b0d6c46782dd2c17582c98988a32ce936be4618daf119e3ca48fd883511ae0d6c0d5911d20aa59d4af5834f1c3a41746f18e211c4a58ac6ed883b1d8e3b3caa492b9225a4ec47058dab26164cfc1528f5b201a0aa48aa938d2bed382e4558f2b2bd622fcaa488cd1e5240447d484e502be382c45c92bb11764524a3c93baa0bb3c3482e88cf257244aa6d7d1fb106a235c46181ab06b636bc0b28e4c9b5f22fc8fd883511ae4474461962b16ce3ef482a96751bb606ac1ad8ecb186a3b3c5d495491896583c9cf93211d523a84b848b1523ae2f6c1918daf02fa44c47198e412db2505cae2936b2e962c2c45c8dad16ee42948548b7324d64a2485390ad25023fdc8b988bb1bc2043cbcc88cf19a25c9c841905b024e2b947dc4de1917e45cc45d8f611e524c746f092ff04da00fc01c91ac9b5f230c767883511ae47ecb159055035644746ed83232cea57ac6d78dc920ae5604720936b2be237ac6f48ded1bde3fdc6c19055117e55244668f2922e641bc45d88b91eae442c01f88d900c6364c6e593531c6e5cb26e4c8c3106a235c8fd962b03560c8c0b98acd1b924dac8fd8835223a57c46f78de920aa22fc46b88c32c56505c45c8daf2e522d9c6ed883b1d9e3fdc8b988bb147602649d28fa922164b6446584e5282a4b4cacc4dc9a3f620d488e905511ae230cb15941716ce376c41d8ecf1b923fdc45c8daf2e524154b3a95eb118622fc7948f6122e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5abca218fdf25fe530404e92cf2212235c7038e0103460e348749608a213233c88490250fea198c99652d3917e1394b3b53b3919e56b487b4ffd91960b941c45549a6e623028a5d1fb1fe556a687595a89d431fa432092cca2df065c8eb88c4a2cf165c4619167224d44cea23947aad8b065cb62545da8ba235281cd1731ee14826a61920911813d4e41b971ca1a345a483f95e321a15d4e1c697531fd54dce9b991d711894dce9b988bf1e523d4c46a903903460d6c89988bb2a86232c8b790551d42452c1a59055074a4534b5b8ff309ca41149e84ea1907e40028b7cea522de4dcc75088bf2a9223347a988d520720d6c89988bb2aee3d847fe90a32a86232c0d195bb1e524ecc9299313015a02e413691b305ba0b9c95a8f0d09ca4b4c9e78f2f1fc620fc80087eb229a39341cb90d52102482ca8990d6a29b233c44b96269fc73d4c46a903906b64dcc8b793132a9223340d188bf226622ec4678ffd1d4a3a84abb8f6124a602b405c93b31e5209b478692d32a86232cb5a88972c4d4b4e45c816b003205f46d890b2a26745ccb6b5039a6e622fc81c91732dad40e69b988d71ea6235445f9549119a22ec4678ffd11724b2c44b96279d423aa4ada88ce9ea73d4c45f93732b7652e445d96272c8d45be8b788cea9a7065ca69516fa6e656ec45f8f2929723ff445c916f2072232a8b7d16f117540e645f84e526e656eca5c88bb1ffa22e47949039107e44cc2a4855125a63f8c80090550fc21fac46a93b3229a3ecc82688d7257e068c1ad952f04da3d54a70853b1ede3b8a7d9c56521453f8e462858711563f8a899c8bf09ca44cc7508ea51d5246247d9819d242e4bba7d9c8bf09ca40e489993732cea1f8446a91891f6640ec8a493d72321452645f84e5207244cc9b996750fc2235479495bb29723ff445c88bb20aa4ecc8a68ea11d5245248d99566a29b22ec81892d1229a461a8a4c8bf1eaa139429a51339156225c46288d72bd6068cabf931aa07322fc27293731ffa22e4add94b9117655244668f292072235483d913304ce09b48a48f0d25fe4b440209473118a5784b5e9363107e4d84b7495eb2afd4d8eb5e903911aa22fc9b995bb297222ec7fe88b91e525524466907b2266099c1368f0d25a215242a892d3112e22fc9b98ffd117256eca5c88bb1e525524466907b2266099c8a492ff008251cc46284e511ae068c7aa8534ad7b22fc9b995bb297222ec81c88d51ffa22e47949549119a41ec899826704da3c34968914925fe0104a3988c527623a8475496bd1eaa068c9fd88d6ad7b22fc9b995bb297222ec81c88d51ffa22e47949549119a41ec899826704da3c34968914925fe0104a3995e109ca5af43c3877d278e20fc3c3877d208e4d8c2cf9446abc323140cb94d2ad7b22fc9b995bb297222ec81c88d51ffa22e47949549119a41ec899826722924bfc2729598a07322fc9b995bb2972589c45d4ffda0de3ff2b13d62711ae40e47508ea9119e4094b5e8f5326e656ecaa488cd1d4a5074af0957722324ce48078f5b11963d8445c93b1051e07749e680432a2e5644a3e5039ac4e235c81c93b11d6d40e6b1388d72072233c7a988bf2a9223347948ea11d525c6c7b0906f22164c7445c8043259e368c465828f03ba1bfc8208f24ae373a8475488d7204a4dcc42196bd117e3ca4b8d9341286e54ac7aa88b92d4a461ab13d3731d423a94abb88bf26e656eca5c9627277e54ac45c80411eb65af40d184e51ea655244668f291ec236bc6d1960f26024154967934522824b9409f8f849b5f55244669627277e54ac45c80411eb63d84b9a88bf119e4dccadd96bd0346475c6d784e51ea63a8475493b11d6e4ce4763904b27da02b40af92d529aa1f942d5944f1c7a3d449e3877b25e14fb60af931aac4f428c9b953bf917e13949df96270fc24d12b13cea5119e4dcc75088bf2aee3d84a9588b923ae40acb1f96a52b7652e47ad8f532a92233479494930b56589c9808da32c1e41ec9679401226a0a3c0ee92e527da1bfc6db947ca77f22fc46793732b7652e4a9588b91eb636bcb5e81a309ca3d4caa488cd1e523d44b5293bf1e561f943c293450a7a4504a4990152262502cb13830920f64b3c04c80970272461c89a828f03ba4fb408786ff2d82232a9dfd3731d423a94abb88bf2a5622e47a896a526e656eca5c8f5b1b5e5af40d184e51ea655244668f61277e524c2d596271b46583c29e9141280251d4a0556279b5e5af40d18f532a92233479493b12c4e44c4afd907b22694efe45f87e126893d46467952b117236bcb5e81a31ea64dcc45f9549119a3a847528f552aee3d4402180b90156232c6d186ff286a4bc4763913721a93d4675293731d4222fcb5e81a32c7e55dc7b09549119a0c448eb93192b7652e4a9588b91eb636bc2728f531ea216aca6a960f07664efcb5f88caa9ab475cb1395d09ea33a949b98ea1117e55dc7b095bb297254ac45c934521aa41547638f512c1d36be45f93730fc25c62b07d549119a3ca498092cf28830a3ca204f539146233ab5ed1d711894dce9b991d711894dce45f9373117241bca95942ea6e722fc9b9906f2a5650ba9b9c8c3033a4dccb5e81971ea6233cb0791d71b5e2354aa488cd1e523a8475494d527621bfc4ab91871196043c0e891d111ae409499e900d21fa41dc715941f0726) (ReplayFast.packedGroup 6 0x47541889584a3e3465446751e789ca479a8cac7ed1c4e1f8482a8897204a4ce48ca9583286a232a8cac897117646548b990e323e240ecb569680ade73a8c758570389ca4732713d1691fee39cc27291cca31b4ec48c64f63a76640748eb8fbd174e230caff90ab16ee42a493594cb273e4c84b6c9367215a4a0458590a516e64a7484b977f2eb6481456b8c1d11965764a0d90cf2c9647b4864941d26354ca63c793289c474ecc71153df8dda578c83f93dea1a3226ca3088bf21a2361aa3bd46128ed3bb680e8eed245559ceb3988d4a5d339c446051d5ab0646527bacd4328c23512b29c8cd1892594a9b3d74b16ee424c853928317524a74aff936716e53aae45f88cf113a589c9698eab280645a49be4fb1a76642ac5bb9093214e42b47e18b0b214a2dcc94e90972efe5d6c7de8fad24d64a047d8932115ae2bb4583977316de4ab495390cf2e46304cbca97971cf641647cc8f74a32b58cc8ca5381a2de230c2729420a32b22eca8688bb232a1fb495d5195a32a235c45d9173112e5a128cac8bb22e6232c8ca964711aa4e04b6b91d523e24ba47b18e271ce255e44604e7191aa0d6ca9e4e27a2e61fb4bb48e2711814e068ca964711aa4e04b3a8f631ce14e0627293811ed622e29c0c8bb27024ecc8ca964711aa232c45d88a71ec65c0cb938ba922e6438c7ad8a3916ce1facbb487ed1f7a47344608b7f0b3646dc8dd8fad2e124e0c93593212db22b5cb7981d927962c5409293ff275a2b9446696bf15da53e4a758231161a535c853963f26be2dcc85694131c064a749409375212e369c668977f21da3c34bad9605252d5bce80e88bb237646dc5d488c311962c549d68ff1119a53ac872963f15ca504c9d988cb046228e49ba8cd11b4e52d2b23c8a32c8d465645d91731196465446a96f30fc2235438290c10a525c328cad4612a7a0d6c4608359232a475c80e88bb22e6230c8b78e2f2d8a58fc7fb94e509ca2334147916723994656a30953d06b6230445d917309ca597a9d9d1d717b540768eb88c4abf7500c8b49708a8cb51944604ed5914623527cec8952c8d4e5e70a91fb118a4c6c993941d2a025b0c2f99403228a412c428933f272e4e5488d8f9d1daa156a969d11b2895520604a9480a8bb5184a2e5677a50642b2a7cd7492e962ddc849928917022dcc8db90a515ae53e273ed16f1cf95186a30967709ca22faa30c8bf28c24b4c46b87e12bf54b4e969901d117e45bc46193b326e656ec421919511814ece45f940322d24ecca1955fba5a640748b788c306b65c644605461a8c2233cafd93b10dfe3ff2afdc8bf0fc24ecc80e92d32bf622fc8b788c32e3220c4460937320fe3af499c53b3a5a640748eb88c5117e45bc46193b328c206ec0d988cf1042208c40c889b2eee235c7c097191ec2502446088bb26e60d6c272907f2d6e57449a283892926502c89b82e505ba5ad496f80ab119636f46d885890b0a42cc85888cd0c7e43148788e7ea8c34b4c9d991d7118a06cc80e916f1186233c82a836f069a0e8c45f94612e32361c2729345117623048b4913726e64b3caf18f791f26226c46b8feb053e4cfa7bcd01d28c222ec9d992d3117e41548b788c32e32475c46281b306de13949a291370156490c45c83af06ee06ec467900d1ef20d02969d2d3117e2094b1752d3919e4b4c44d9423117e500c8b493fb103e578c9b988c120de22e4812933d22e622ec37f88cb00865c6446184e5268a407491b88c51ec25bc4806881727624b2c17288cd21fa3f7470a8e7f03ae076c6fe8ecf2ac6459cb418e6ca847508c45f4e6d918a226c98c92d5242e39b49d75423a84658beb1792d2a847233cb6188cd0e0a1bfc45d8f6b259622e2b17c8cf11361394b1752d391ae407446788bf1ed622e427292d3103e208c38286ff28464d148c488bb26e6230481f88c3224e50f473f92cb11994b4e45f92d311764aeca5c917310321f9cb6352d3919e228c45f84e51ed622e480e88d7246e462499c92d3263258fcb5288bf11ae462499c901d246e139496993192216500c4679169209646bc461838f1fd6402c1b987e12b9220c28d7c8bf11ae462499c901d09ca442ca0188cf22d2412c8d7838f223a23043f0903ea35f407446b88bf231248dc272933925a64c64b1f8f6b11724bac8d78e99256a4c2c2b98edd1cee36a42f985490bda398c85a946aa56b235c45f918926723dac45c901d09ca4b4c70a88cd0fc24d14b8c92b51182024c1ad907b1bbe5d4a885c8bf0fc23e02969c8bf033e068c7d388c32cbe23028d7d01d119e46bc7ed96ad1f4e50ba89ed63f02be1efc3d7913cac1714f428493c6a03b233c4519647117d4ece46788a3117e475c46293b31186591c8b7901d26194ece9d991d7118a22fcb0592d3119e45cc8b4940320de442c98e88bb11725a940218fa90b0a16247aa88cb2c0e52dcb8c8fbf11ae23043fa93731e1d581e46786ff242e500c40887e50b56581cb3692192d65581e90b91731176500c8b49373013a068c83f88d7204a581c996904722d94ece45f87e11f01582e45188cea96f22fcbbb88b922e6442c45d96a52e3252dc7aa52d3919e228c45f92d327620dcc1bc837b22e622ec136826f1196582c46084e50fc240fab05c8bf23ae23148b988bb09ca41bc45c940322d23d84467960b26e64ecc83f963f2456)) (q (ReplayFast.packedGroup 6 0x592a83acf492c0a41d285fcf7527662e9c5b38fbd16fe3eb493588c329964e7c99088a7236e2b5c85f96d919a2235c3f6895d11aa58cc1368f5f24124154ac1967310c65c9c3f58d5723963f1c43095ff09ca5084a4d8b0b14762ddc95990932bb2429c8ee90ad16e64a0494e90972efe5d6c9028b151e8a506cb0290cf220e566c70a96689d1b233c8a68e8c9d773aec7599620a1071f846c356f189ca479c29c858923693b562cb97271daa518445c94932c66550c13795832de237fc1a5834d210656d48eb901d1c32230c8b7819f20560e3cb2d963f1b664574a8a8572a10740742cb88c32e4e45bc76a94612b6a420ca7791672dea39fc94655b5912e235aaf3c7ed09ca5bcc46795e7112e56d2af3d1d7203a3dd49d98fa9119e3dac3f090552c66560c60e8109021e59cc66884e52c7e5bcc3f6970911aa2d9c7de902b1aae067c58a858b236e3cdcbb491b305ba0b9c7f88ae521563f0cbd28b7716163d2493290a9214a4f3c9358b731e5e4a2480f95e7214e523c93190832c9e3a2474383970a7242b4990904b21be3fccb1596cd25022b5ca1a900b06e22dfc9808aed10c24d1c94e848128f6425c7878e152efe468c6258fa0a4c73dd48eb901d0b162c547d4963f2056355c5b384e52de65da43f088d5119e3dac82a87ed2e123344b1996732b06307416e8ff11e6e0b9c57297a51e924f3c797819f24c60ce4196964f2712412c466958d2ae61abc3378df8aed33dd480e93b323963f1c4678f6b11721f8482a96332b063074084810f2ce633443f6970911aa3ef40cf91b726ba5da413680bd16fe43b49048a3b291e3eb4959932124d647f4aec95c3161a535c9b38b73215a4a7494090972efe5d6c9028f452c0a49947d28f0d00223ca41cc8f0f1cf6592c86792a7255a2dbcbb98b072eea0c8414d93269e8b3dd49d9920523963f1c7a2977316de4ab495390cf1826566c6fb93f320b249c4b5552639eea475c80e93b32c7e40ac6ab858b1e6e3ea44678f6b11721f8482a96332b063074084810f2ce6334427296f30fda5c2446a8b671f7a067c58a91b723ea4d74bb49263068e09b405a80bd01722dfc6e8832321da482451d948f1f5a5e647a5932124d6499caec95c3161a535c7a2936716e65dcc856929d16de4a0484b92ad2efe4a9cbad9297219e2b94b2990c7210e42cc0a48dbd2d613f6e76b87af278d47d63f088d509ca46cc17391f517523f6ca7387af2c153f6e80e8f7527662d9c3f088d511ae2c5416e8ff105ce2b948db91f51752532c9cf932115ae2bb4583977316de42ac5bb8fbd1f862c2c8528b7325124a1c93588cf2c6613947db8a3b2ee24a0c85692811fb6060c85f95b1236642dc82a91d5183a512c6688d5723963f1c3f696f32e1258fc2c58fa91e6e432c7a49689250a5dfcbad9205208e2dfc9b997291e1e5c8473d92a5260d411e9d99205236e532c8d49747183a2c549c390cf1826566cb259797208e302460396392266196c3278a1f144211f487550cba03a233cb1988d709ca420c8658e4d068a593cb158f2f26e2402c806904b29e2563499f85eb0bd2185c1f6911b283a43ac3439334a3eb40747ba93b30fc223541738ae505ba3fc48d99055119e475460e88d72c6659cca258cd1162a355c8e58fc70fda1394b79970916ce47d4b1f858b1f523cdc7b597a51e92420c8658f2f072e579cb15948f16fe4c84bc257a5a76646dc46a8fb116fe5ca495f826d017a43b4bd251f5a7662d9c58a90ab16ee3ef48db87e111aa0b9c5728fc3161642945b99289250e49ac85390ad250246cca2587ed09ca5bccb8494e723ea5144a5490e92dde3cbc3d78c4b279e15c47a48f0b1e1230d443697271f623ee48e28a551f2a47327edd1d72766407458a944b0fda1394b799709236e1f8446a8b671f7a41547ed931915ca58fc776922b227a3f0ca7391f528a243a4284960b0ae25d2c7978f09117628eca478c4b119e33449f98ba91e162ddc436958326422c2c61a90a92e4e307456b94f9214a49ac57690a716e62c1c856977325022dbc94594c91c462dfcb4497691e924f3aa25d1d7203a13943f088d520aa5614465944b118645bca6d8df323660b9cb3793192d0658fc915833b119e3854a7385092c6623348f888d72ce650aab37d01d2896230c0cf91f111ad37ce80e944b118637cc0cf91f111ad37ce8eb901d2896230c8b787e120aa37cca6d9585119613947ed93192c7e48acb5794e72cde14248f888d72857219ca1554dba896230c46094db23e2235aa6dd01d0fc2235496a819d2b0a232c1c7835b10c65da4a1a833329b5512e8eb901d10ba218c43387ed2896235cac288cb09ca233ca1a8ebd241a43bc91e85ab1f4e4dcc38e87212a4243244608e9d245640ac98c8f7321aa39942a491c72cf13af680e95851196233c43194350fda235c3f088d520aa3a9c75e8ebf0e56459439287290d6e43cc1ad95672a5a068c9b483ab066640ba879c8c10b2e43cc9a38507281e43ac985544bab0a232c3f68863119e589ca1a8e8d8e4e43bab81d1732e05543e80e958511960fe48b9970309ca1f8446a90552982233ca8796c3119a0c44746944b2db64382746d01d22e6124c46788cb28a214e47468e4f0b82230496a88c326ae3d9c8704e9f91963a7c76093c30d564b8aac2c7e120aa560c45d9173119e) (ReplayFast.packedGroup 6 0x4072ae4c161203949160ae901c9fbf043c80e5351821240729adc1bb2039469e0ce901c9ecb246c80e51c38346407298dd1d726353abe8eb93189f7f475c45a530fa3ae4c3a986d1d72619409e813901ca5a7057c80e569f917e1f8495d5301a602233cb0c88c12d3e1fdc70a88bf25a613943f096f3248651dc8288fbf117246cc3bd8eaf2762578c46580432592470c33f9196ad3f475c80e93012c3223048b788d7033e5a7c45f87e12632515ca30569fa3ae407446b819f2c32230470a916f263258fc45f84e50fc25a7a980c8a3119d5866b0c88bead9f5b3c29a5619a3ae40740ce8e1522de139498c87c32c315cce3fd93109c87233c88d9138a5074ec475891391195488e91188cf25a722ec45f92bb2c66599eac288caa8df57d49665223a3ae40748b7922311ae067ca375223a03a488cb3388cf1d62232c9d8815f252a56b48705667a03a057c8eb9667244645bc71792d32506390c82a8f80a507488c94a52d3917e233c46b889d22d2500c83792d3204a22e446592832e664cf2b33d1d7203a599c911916f02be4a54ad788cf25aa38bc98c912b20aa4c848fc88c111ae485c80588bf09ca3e04bbb8e6b1ec2500caaf88b9260240946ff94810a1614840a496af02460d1c7b291a712c24d6aa40d46529024d42b33d1d7244645bcb3380bd2b5e415495d4fa38fc24aea911d223119e3e8c7ef87e1117d3f7e8eb901d22de3f7c98c924520a13f7e0af901ca447475c80e916f2446235c0cf946ea447488c467895311961c1445d804b27623f7cae4852b0a625abca084fdf92ae22fc3f094772a924342911d223119e3e8c9755223a3ae4074467916f12ae1bdc9118fdf1026057c98c94192679488e8eb901d22de488c46b819f28dd488e80e88cf12ae057c96a88c128ee1f8445f4fa3a3ae45bc7d1889b24455186a30913ea26b518489a5311a8c24c42828d46120a153261ab88d4aeff09a446a528584ce23527edc35b11a942b616a88d4a5070bbc46a529585ce2352990c34d11a947e61a588d4a4d709b446a4f3d924e2352758c26f11a94df616e88d4aa07540c46a4f699ed214fab13d62726f948ce91988bea07f40fc45f52d3a5a6233a751cea31d615c0eb8188bea5233dd49488f3ca4d33dd49345287a7664a1c93550a9a76642a49355095a76642549354fada7663eb49354f3d9eea3cf48fc5383a7064c829cfd39f264159de9d99676ae9f4eccba74ffba7663feabc0d3b32f015b664539674aaab40c4aaa88baabbf3854aef52d3a5a62274b134ebd9ec245cc98054f1a7624cfa702c7eb09ca579ca54518fa58a463c70283daa9e7233c44b93faae3323048db8b7f19a25c64a7994f11d7a179c2f490a31cfe4324b6c5755a7663dd46ab95fb183a232c8db8fc3161a5d5458a90a516f24a54849928724d613944678cd11dae1ebc9f98b072ee62dd494e9283215a4a047ed8b6716de4ab4942977f2eb653242c585890b0a3cc444b91cb1f8e4fac5d497190aa259a4a2e8f9521923854b6cc8cd18965b629f5d3b30f5e57ec46592a72bce433c9f58c1329c641fa798cf312cea2ea4af354c9a7661ebc76b857129923c24b93886c9fb74ecc3d784e5162a58fcabf94e51fb63c247858c4b175221b461a972716ce5e0a9a3d1d7276630744658b1519a2233c86d8b672f065c9a71ad1fb10d95e6e80e88b911960744872815f210e08c4183979b1c693aeeb1988cea46713d491955739c2a54a4ad788cb276255cc75d923ca8bb407446791731176235482a9583183a232c83788b909ca45a4a018f610b2e426c88d8ebd15ca557c173815f28ba4c4c8058357268e15acba18f5b119a5cd470d96932e8a57bc0a45347919616142c485210a5e14c49a493470c2e11fc76092e30d5656a2b6cd01d23ae3dd49d995ff162a42aca65939f26425b6458590a516f24a545b38b7325124a1c9359367215a4a0494e8ad715da2c1cbb98b6f255a4a14bbf975b240a45cc45d90552b06307483788b911aa4b2c8e58a3b2bf6165c3f5883f2462512c300931b1aae185c7e38f3723da592c60890cf184e4e1c62197472e9a46a4959926d1e92287c66b80ad25424d74ad393cf290a30f275ed3b31eea57fc58a90ab29964e7c99096d9161642945bc929516ce2dcc944928724d64d9c8569281253a46dc56b8aed160e5dcc5b792ad250a5dfcbad9205239645cc51d84e5280657eca3f909b256639ecba39387219e592c7e38ebd1aad531646b94c5207e4154272858b22524324a9088a7231b41bc45c91731176566446a8f610b2e4634980925326ba4afc80582e72cfa14f48da861708fa4782a62d03f22e622ec82a94c511a940fe272903ea17f233c45386b52e765c72a4dcf7523ae407446188c10b2e2dfc46b87e111aa532c8e58b6720aa512c8db84e52e06355cb7988bb14763f1cb8495831196526c0af95af05ce42fc1368b1526263cc4904900b203e408495994df0c2a185c98d9623283a54847b1549ba7661f8482a88c31182165cb8188bb2b06307446584e52de65c2451d94cb273e4c848db8ad7174e2d9c7de8b7f1f5a49acb6c95ff29362ddc84990a7215a4a045858ae515da47745b9929d212e5dfcbad92051f9656ec7b995610a922c54bc24fcba766230ca65939f264223048db8ad715da2dfc5d3947f21364acc73d97471f96))) (q (q (ReplayFast.packedGroup 6 0x438280cd0392e1e0edcad7570f917e40e43f08f81280645bc4618f17207e23049b98f0f09ca4d14a4994f5119e578cb8788cd1c2a430c80c90d12622235c80587fb23865adc7c1917d1e255c3e45f903922de230c46792d30fc240fc46093731e2e578c99488a32269488e81f88c0a07322fc81c88c32446139496988cf2c8e4a547579411234e235c4608897209a5bcc3f6970f237940e645f84e525a640e481788cf261e4aec81f88bb11824dcc7f491c30622235c8f192951c8e44ac0b8944111964b2402590e511723af42c5952b229e576aa20d2d3205e4c3c78b903f1182233c9b9911b28813c5e45f91691e2d510681c92d3205e4c3c467903f11823fa418893732386235c8f19295202e43828f1d32921a1391e969902f261e4aec45d93b1207e230446791c311ae40e47f48311252a3ac4465901721c14c3e45f92d3261e40e482a87e11f464a54ad788cb26264ec472388d72d1e478a723c8cf1c8e4382990d69f11764c849359440ad873d846c34fa3917e41543f08fa2a073233c96988bf119a385481c96c30f8638d444b96c911ae485c96394111182230c8ef85972692458ab61c8bf119a5b0caaf8e152a0240e445d92231186428c98c96b91f4e235c9418e431d7a232ca94969920aa05c481f88c09f4f22fc70a91632d86470c7d388c10d5e599c81f56b9917e385485196c309ca500ca8093df0fc25ae481f88d7238623027d3c8bf1f4e3ae499f5163917e458c851907e9f7b2d9c7de55d9abb24f94460578baf163dba83ccf5b28b21efc83c5431851250c284acfbd1f5a42547ac8ba8a4a7230496792529fa333444678fd119aa4a6c79f92692522472c900945b251e334a7acd28916ee57fc7ac4e359c6a5232706c8330f5e21ca962c66b267d463e8c792c51c1a0f6a7a3d39f236e2b5c5768b072ee62dbc9568f471f5e2dfaaa2d2a7254a2ea4a659544a09b59d44b094b4a58f4b1c8e1904d11ad36f68598dbd2d2554a6b4f952911753e8e7d191cea6bb3e8c82a92ba9f475a7c4678fa32c8e22fa7d1cfa32f1e4d727d1cfa31186233c45f917327625a7cb238eb12dae5a1444b88d71ce22304abc87ed2d195a168b9969f2d094696ba491a51fc13e8e7d196452a56438a7d1d3b1117e2c547d18eb12efe3cf4b4f88cf22e65b0c46690e31eb63fdc75d8a3919a23e8c5b396852466572c44b88a72e4e555446b8e712f3647544608b7f15ca46dc95d9703061e46ec3f68f431fe23d7c9d95685acea1fb4b424e1391ae532470956cfac7e0fe4b67569f917e233cb4f90d31186488cb56917309ca3a5c8ea88cb1ee20fe438091e7092658fc2c292d52056230446b968b0d564382869d69f21a5494e7ed91c32261434e86988cf24a65ab445f92bb09ca4754a258fb70f0e232a869d0d32e6e233c92996ad281222fc95d938123aa512c46088cb0fe21e1c9b9950d28a20fe4abb85851d3e124a869d0d322e622fab9bc8cf24a65cdcb5688bf252a4b4c8ea92bb1196512c1fc95ad0f0e4b82929d055257554f64519134aa1f2e9c82c4e97a0aa3a5a7dbc8bf1f6e2304a87953d11ad5286a5088ccaa7b470c7ed953cad5b22fcb569038aa7b45cca9e9253261a232c05e9541119d4076188961911994fc69568e22a84f46cc3c69427119540c645f91e720624fc481f8ba915ca22fca01920922e628ec9c1974928d24acc8fe8aed161a535c5b991b72e8e4e14bce8b6f25165e04a7c974f23ce40c4272934511ae3344467935120de22e48b495fb1ec24074980823103a25e3c7b490fd238a3aacb1397651da94c0645f940311ae233c8b488cb112e589a80ed40322d2233c46b902529e14fc6a01906f11ae22e48b493f11d7a4ec4a7953f1919e02b49f888cb12a653ca9f8c1d12f1e19cc9f85619917e1394b0c8e150f8615aab0cc7c3117e488cb0c88c109ca5bcc80e88bb2602233c7708f81280645bcb1f8e2f11ae40949419319242e385486e941d0b16433445c94151da65b9446591390d5e390c76694671b6a1a7c337866d0cbe5634b7887cd266d5b968b78e2f11ae4c6490b94031182010cac1978f2a863af499096e51bfe520480f95b506224362adad1972b6a3c0a769c8d72506500c46084e51c2a3b4c46580432b065e3caa18ebd26424b24b7291971bfe5204766907f25b61a2c748931ea5b737fc46b90e125b6556483090fd1d6a37347188d8527223e5a769ced32e153b86b0c88c1117e407445d88cf09ca5bcc70a916f1dc23cdcb1f90dd1c5e507446b944b2b0a3b9446586af272d3b86770944a9e6f22fc2728e150ad54e5e7218ecd0d3d407645f8e1520714006800901ca3af475c9cb513da27a40729f0d1d727c1404680e91d720213e9e7d3901c9d733ae480e54b5a0024072a2bd45720394de69bc901c9f533ea480e502ba3ae40aa96ad2d52039534e80e91d729a5477e8ef901ca633475c98c55d1a3ae57427f4cfe92039478e8f1901c9c5f475c717522ba4564072709ce1320394396872901ca46348c480e53d9a7b240729d9d3b329693dd67ba8f36a19f4ecc8675765a7665d92a6fd4df2039596eb2d901ca983530480e55ebabd64072a7dd4fb20395076a0e901ca813502480e5217a42e4072a46d1d729194b1e963901c9f8f3dd47e34faba7663eaa82cd3b320b150669bc901ca1b7475c86d5411833e) (ReplayFast.packedGroup 6 0x532c9cf94c3256647f48d295d9161a477494a929d2cee2c1cbb9977d255a3fecbad8c43187e3f5c80c8ae519a2233caa78de52a1e4aacb088f3f24d2225c8e5554f9ed622e499092232d5e572492290911a3e2e0458a95ff21563e7484994cb273e530c95991fd234a576458691dd252a4a74b3b8b072ee65df49568ffb2eb6310c61f8fd720322b949b988cf22363f6c8e18cd11e1a50fc61c8fd52542335caa792ab1f5653941c688b927425e6414e88971fd53eae144838d1702488caff8b152996367c7d590591b3a416c5d394cf1cfa53cc83c917aaa9f553c9d38fd129ca312ab93d7272ce9543e78692532c0a059c6cf950ea7430c844669321045e463c7864eada122347c95d903f17022c54aff90ab1f3a424ca65939f298628ec95991fd234a576458691dd252a4a74b3b8b072ee65df49568ffb2eb6310c61f8fd72ba2452cafd94031fb6488c8e18f1719a2233c7b5931b26324d447ef8fa31d5a3cfc8b796af2c222e9c95590591b3e4e8c90393a12e8e2b3c5668d9d0272533cbcc88cd064208bc1a255d1a6e6452c83f95fb28063f6c95d903f17022c54aff90ab1f3a424ca65939f298628ec95991fd234a576458691dd252a4a74b3b8b072ee65df49568ffb2eb63ef4940922323863c5c66888cf1ed658fc7aa858b26324d447ef8d1f267a4244aa18ae51196307488d8e7b1822309c6218ead22de2e9ca0d90cf29c630346118c3f1fae3e8c79f9611255641646cf93a31e92481c9d09747159e2b3409e8139268a5744b7a97992d4e4afc84583211b9e47227d1d26929e6472a756d0ab1f3a2e048498fbd250259d4b93904d2f2a0c8c19090cf2f32367c952514ba4464be2b19c8bb2c664d74465504da09a452ca5a5489adb24154927509596ce42527accb671eb13d1e5b38f46aa8b2d9caa2503196ce40c2713ce27117d579eaf388beaeab5d5445f5195a32a22fa8f8d1f1117d5316a6288bea7bf4f7c45f4e059c0a22fa746ce8d117d577eaef88bea07747c445f544ba89622fa943c7e1117d57eeafd88beac8f591c45f549ba93622fa8c6d18d117d479e8f388bea107420c45f54f996ce53e2823cb67208d5e965b397a4ae335c6445f4ebd9d7a22fa7decfbd250d47d68fa88beaed32d9cbb488be9ddb3bb445f4fb196ce3ec2854cfbd21513eb67de8faca7c34f8445f534b96ce4d2aa2bd457117d4de69bc88bea9cb539445f523da47a22fa819c4e5117d48ae91588bead4f5a9c45f533396ce4cca6cfcb671b3d422684488bea37b46f445f576596ce5d92b19d633117d506e5b3941aac9b593445f54c1a98222fa9c3cb67270d404e80988bea9c3538445f4f6b9ed622fa9d1cb6727453eae5b38faaa26f44dc45f5419a83222fa810d021117d43be87788bea0ff41fc45f5493a92622faba2c597117d431e3f688bea10f1fac45f5403a80622fa8b4d169117d45ce8b988bea0df41bc45f54c98b5a22fabbecb6716dd4a565b38b729f3b2d9c5bb522389ca22fa813d027117d4cf699e9223117201047ce52239ed622fa7cec8bf1f3a488c82a92952b5a5df446093132992402c8de93b10fd64b4c45c90870292431cba28343068e40cc797900d2076233480f94891d59421e45f90871f3a488c82a88cf252a56b4bbe88c12626402c8de93b11f46232c99e92d3027e142ca6f931b016a36f446686af20ca218470a8eaca10f22fc45c8f9d2446415446792952b5a5df44609313201646f49d88fa311964b4c09290870292233428586af25d6218470a8ead917e50bca808ead2005488e45f933d1f3a4a54ad692d3207259d4911931b1fbe4d44467889720023dac8fd88b900823dfc46090631fb65dbcb618ff3015a0c8418c90c727a242e48b094011c4a362a7bfc8bf267a4b4cad69223263640e47b588b9008240047ce92951efe3d8481b8ecf283a50a47ad88cd20665cd48638dbd029140de45f95ad1efe3d8499e92d324464c6c7b588b900824d447ef8f9d252a40dc0a48df906420c8c71988cd1b7a42cc8f997349c6722fcad68df90642488c81c92d32636233c80091fb2cea225c7ce9295267a3dac45c8041206e05247198f7f1ec2139482288c3282a4d447ef95eb1c2a43a473f947b0a623a2c2978f091cb255cc8a28851272a156cacb915d1afe38948584df9917e56b4911903925a6233c80091fb2cea225c7ce9295267a3dac45c8041206e05247198f7f2806139482288c32de657ac1a18347264e40cc806904b119a37e4a788e1521d239fcad7919728f63a2c72d8e211e0e45748eb5037917e56b47bf940309ca5bcc99e92d3244640e44678f6b1172010480091fb2cea225caf58f9d252a431c1a193271fe640cc806904b299223346fc94f12e8a38548748e7f232e3cbc81b947b1d16396c8eb5223a822470c91188c2a67b22fc45d935d119658cc4674f9d917e40e4b2388cea033233c45f903920325c9cb6c8fa311961ad47ce91bd27624baa7cec8bf2072591c94a5019917e56b481c8d571eea4b4c80c8f9d07964a541a183472076233c80695ad2072225c436887f267956b645f903911ae47c48265019917e40e47ce929526264154467970f912e59d281cc8bf20721faca255039a0725c3c94a9019076e4c4a80cd70f2d3e40e48b788c3207e23047ed88d7203222ec75888cb25a6233c94a95ad2762)) (q (ReplayFast.packedGroup 6 0x3fac9938fdb1d460cb4460976920213986b8e88571cc250d496788ca9cc356b4b8e91fb10ba215c42d9173291a389c9118e611eca3fdc73b8e99285e4324911971d23f64a1c8e68e73204a412c46b8feb1fb623048da8e05259e232a702d14b2b5a1ad499e8e04a2e745cc9ae8ff711960fe481494349c4f5c7442b8e272e755c76b8e91f111ad5c76ad692872e3a58cc9678c1d11964cf457290552ce62c54a9c8f6b210e512c6ab90e9119a312ca78900d19a247c47ba8ea3202245ac82d97af1e925e94b848f5f2de649ac95f88c0af4b452c94390552f4a2e047d851f5ab5a4a1c8089411259e232c82a91f5068a230495f8fdb015a4f428b5d16b215a4df49fa54f1ac6653c48f88ea3ab5a4a1c82a90872896355cb399411267a3dd475188c1257e4b0c93583992ec6494a751d5ad229658fc84392872a722c5496788cb15ca46dc75196cf29563f0cb848a3b1db63b5c3d7974b27e615c46688f9d16163c2c85490a5186a4a54944974f2502579c8de926b28d23d1e7a397711c45579ead692cf11960cec8fa54f1ab5a452c943963320aa54e4843944b1aae3dac58a9673259e3074465933d15ca404466894f11d46579c702970929561424797919527e63dd4bb497a5215a4df4b8854f1ab5a58cc943901128224c6482a88c1257e3f6c9d8926b29e202b489890e11e4143a68a595ad250e58cc82a9539210e512ca0892cf11961abc87487c32c7e579c7d492132632230495f8fdb24d653c405691311e433c840bf8feaae3b421ca25971ca2973a345d455ad91863a3674695ad1196452c46b92cf1e2e233c911903f11824dcc787958311364f7c3fa9050ab0756b4465935d11764b3c9118eb12f1e560cb1f93d9259222e4837952b229e576a9ecd22321d22332ac1d14b11ae56b446592cf2e1e4d7445d9583076e452cad688cb26ba4b3c45d88d72a86402c78b93d92c294b3e9ae88bb20aa4a1cac14e8da18e500c7c055adab5a233c8a588d7112e431c7469434a8632334a1892ceab5b452c46b88cf2b5a3c5c41b914d112e446c99c90f7230a4fec43987270e62500c9669033247a19a43358f770ace14ea8a5c8cf22964a1cb1994c923ba488c82a8fdb262646cc95f926b2386560c465933d2ce63dac45c90872896532c7aa931b27c20cec19e8333231e3c349688534a997532499e8ae529964e7c467914b250e58cc8ee8b1529f25d24ba58f9d1f7a57fc58590a5252a41547ed931326fa421ca638ad715da2c1cbb9977d251659dc940944b1aae4afc93590c71ebe4ec4a6191c326e6560c60e88cb2ce633447b580bd21de3a9c51d8e7b29e64acc60a91cb269630ac7e38ffb240a592c86790752a893a9e7538ea921dd47765bf94c9267a2b94a65939f2e9223048db8ad715da2c348ee9295212a3d6494e967725025d148a59055119e4a1cb199583183a232c6688f6b162a57fc91194212cbe5bcc51d94032bf63d1c7fd975b1ea6355c843921720765d54a70963f0b0a1624af393192e3256c48059151262653cc9be91cb1eea39347e38f231e92411a81dd14b210e2304911965f2806532466888cf2076526a90bd4031182485ca0892312cfe4084bcf902c9ea7452c843944aa993452ca64944b210e452aa64c8cf2992488c2c5971d0f7215c42f791cca993452c94388cf20aa45a4a0194c91ea61ee485f94c525d2232aa64c58b2296532494388cf2c664154a1390390a7a493c28484fd2c3a45648649521298a22748c6524fa2964a1c82a88c11fb6493a8a5c8cf2c66452c81f88c0a6674cf457294f92e9e5d24ba58f9d21524a0460a8c2b240a47f49a593331ff64a9c867964aa297470c9b98f17119e488c8a58d872bc641fca7a93452e66511ca678e151eaa430ca0e8f130bda1f04a3d5447919e452cb2393731e2e578c46694472c7e4ca44519134a88f452c46793731e2e578c6c3907f288e5cce3bd9732a88f452c4679223288e564c4518872a88f53d4a23514ba57640fc5c08b152bfe532c9cf94c314764acc8fe95d9160e5dccbbe92ad2446470c9b98f6b11723f6c8a5907f1e4e574485590cf28364a94b6c933d15ca4e1c6cf97471f4a4994b028acf159a36747fa80170272533c86d9675200257ac2fa8570a1b7436cb5793511fbe4e8446c56d9a57640fc5c08b152bfe532c9cf94c314764acc8fe95d9160e5dccbbe92ad2156433c952941b2ba24dcc8a5907f1e4e488c4678f6b11725b64aef903921b64b544668ae526a23f7c99093871b3e5d1cb028f49159e2b34a028d9d1fea3c349ac813d1b8a45649e38289288a4844a2c931f2bea450a855cfdb2a864dcc78b88cf1196446cb4788cf257640fc5c08b152bfe42ac7ce909329964e7ca618a3b256647f48d295d9161a477494a929d2cee33447de9281160e5dccbbe92ad1ff65c8c8a595fb26e641fc4658e7b183a5e54b93901915ca30346118f172236304cae8975b29c63ab484894e5119942468488d1f17022c54aff90ab1f3a424ca65939f29864acc8fe91a52bb22c348ee9295253a59dc58397732efa4ab47fd975b188630fc7eb901915ca4dcc83f8e7b119e446c79395fb280633447b588b92642553c7d18f3f2c224aaca87943f18723f549508cd72536335495897872112312a7d1d4031f45553e7b588b92642424468f8b81162a57fc8558f9d2126) (q (ReplayFast.packedGroup 6 0x3a34ad692d5119a3854b0c87c3236251ec72e94e50b121614aef92bb1176486cbb394b51e0e45149c588b710a6235ca0891fb2cea3efc7d486af1fbe4d44a0e94a1275a540483f911b267e412c3949663264e4e6478a83210646527296ad0c72b5a4b5495d88bb24464be4bbb8f81268a3d8480888cf2e1e235ca0893b129da452c46091371fb602ac826915b225a0c64997514ba18e591c58a914b257622ec97c9011256e4cf457288cf2e4e40046688f812bf6500c9119345147646dc7e1974b1f3a42a4a0a8a2129865bb4a3f85c116fe3e647678ecb2952424ca14941d186a157cba78c4b15fe4a047a35415a18e591ca0a92f9256e4cf457288cf2e4e4004668909b1d4a57ac3758e7aabd7431cad68e8d25f2233cb8788d7282240047c092232cea57ac52a8a531f2a487c9bc856b28f63abc2c28f0903024f2273dcb15218e591cad6914b25f2404495d88bb19a2233c8009727256e4cf4572909b1cf646dc7e18a3b27062b5c5768b0d29ae4a54ba58f9d215253e4ba792811aae5c3c8e58fc711ae50447c095fb24464d1496a96752bd64acca499747270a5e74bbe928b2f025d6c60892ad16fe3f6c7f5954318394ab68a595ad162a4cf457292ad254e433ca719797046241648b593a32f5e3b0a84dcb15218e452c8db8fc3257628ec9c18ad715da2c34a6b92952e963e7485494f92e9e4a047c095fb2806488c7cc909b25664dcc7678ecb2e8e2dfca148c35270a5e7494e8c4b2efa4fc29d8d0c72b5a452c58a92f91aae4aec45d9011119e5c3c8e58fc711ae504495b933d15ca5c9c8008cd11f0257eca019223268a5ddc96a8a3b2cea57ac9d88eb1250a49ac0568c1d21da48249cf92b32e9253e48fe95d92e965d3c58694d71f3a4a54854928129263abc89b91b71c5a5e74bbe928b2f025d6c7f58b7f255a4a9c8678c132f2e538c82c909b27463ca490392991e193fae8638b152296591cad6933d15ca5d248fe95d9161a535c94a8d572e1e472c7e388d7282240048fd95fb26e617242e38fdb20fe41347f58e7b063a3db499986512dfd44dead6941111823f6c89b5493a18e591c746914b162a4e7cba492bb14764acc8fe95d9161a535c94a94f92e9e47ec45d8cd126a23f7c911934529263e04afd97772c7e4d6c922922b2afe53948df91c51e12312c8dc929d2f025d9456691b72f162302808d0c7162a452cad696471f0257eca018f612eee22e49118e6b268a4b5495d8a3b11764be4b3a95eb1aae40447d492d32b924914776922b29825064a72959915ca47147258e8f07ee57e49bf8f952192312c97f8df51f5a5a3ca798eb124d629544678cd111ae3dd4904939f25665d24a7c91fd2bb25d3c58694d725024a5494e92531e5250fc83f93472cc64b148095253a18e452c58a939f2e923e04a0192bb1176482451d92b323fa576458694d7252a4a74bc094f92e9e488c9a294932bf65ddc7869253012246dcbb252d5a18e4be4b3a88a3119d4be6ad690c72c8e488c97c9403119e4b54a0888d7112e4bea96ad5ad2c8e431c96a88c1119e488c8b79319261a58fcae48eed2456491489e94570a125a7c37f9310ad3f431c58a8e8d2c8e56b4b4f92230ae240e48f393452926505c45c92f92c32312c45d916f264240c41c7965b230646e40a78f2b20263c44335866f21c2384a96ad5ad2c8e488c96a91a7268a171491551a7ab5a431cb2392d52d3e22ec8d388cf248a4074a698f6b117258fc7ef93732446586481c916921064d0cb308ff7285e4c84a818e7323660cf444b911b2862383497d92eb20fa3a849668f6f252545a6b2390c7119e4dcc8b49403223653cca81878f2a79540ead688d7071e4b54a6991a72d3e22eca818fdb29f602b4b5b8ff323f24f42a17ce8d2c8e56b4863916f234e233c80e8f6b11724dcc911961921064d0cb30942f1fee4c848d08f5b1ce6512488d838f0752235cb6594f328de4552b23d0c72c8e232c9ae88bb1d625e3c80588cd2592505c45c500ba18e56b474688cb2c8e4d7445d954320165e3c9118eb12c323854a7287c32c7e3ea42c2921b0ada52d4a0e88d71e124eb47b595011d9e3964a0894ef22f24514a0188b91d5e2304428939d008650549ca8ebd0ab606048ae94ad1e5639d480f9464ac8f232cb2388cea79345149e4855aac8f56b486396472d3e586445d88cd248622e40e88043232a08c46d190c72b5a4074b4f9223268a524c92188b91b0e3d84b0c88cd117640e4a0a8e831d0a23048d394d325aa3f7c9a8963f248a409c7b48573236641a40568f5b069241f4973935f1bb236246cb51958b1646526d1d5ad218e591c6c3916922de368c46b9411071e4c64451963f2b1644d4a3095e328ae5522ac5d5ad24464d14a49916f0f0a1decac54da3ac8e226c6d190c711364344a3b95489b4756b4863969f248622e46c3940322d2586446688bb1b464ec49fd5195a18e591c91193451b0e45a481c878b115a14f489a94612bc6170caa45345a68a431e86388cf232a235ca4492cf119658cc713971d10ae421c9439089119a312ca788ea3201a405c1a2916b26fa0c6479191f4a9134b3c4659223250e5c7442b885d29121ad47ed88c12de65cea713d5ad22965c748fd885d10ae355c84392872c66389c8b9948d1eca2c547309169259e232c35a86af286a312c812904b11ae) (ReplayFast.packedGroup 1 0xad69647218e4b5446696191c2a1f0cbb391b1296a3c1c911964d28f63a346c393451cd641fc74290232e663c4a746d0c72c8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000110022010000000100020001000000000110100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000110022010000000100020001000000000110100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000110022010000000100020001000000000110100000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 56, 96, 113, 128, 160, 169, 173, 184, 188, 220, 253] 0x2000000010000000110022010000000100020001000000000110100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x87)) (.fork (leaf 0xe618c29833) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf3de0258)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbdd742e6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x125e44274)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1942a845)) (.fork (leaf 0x15e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ce12266)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x142854)) (leaf 0x1f63d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1021e43a869) (leaf 0x14e86c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1308b0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x121892)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xe65c5250)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x149e8c516)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea1d439865) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11f80e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12de54278)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2b5))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11161b434)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe05b9370)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x145683286)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xea1941a825)) (.fork (leaf 0x19226444809) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106e06262)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd45a1246)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13a66d4d8)) (leaf 0x3d03e0780e91c832054068)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb4d62234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11e635270)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12a8a4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14785e)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 39 4 (by decide))⟩,(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x6b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xf7de825a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x11e80c)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x129e4c276)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e440879)) (.fork (leaf 0x16224446889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x134838)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12681c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14267d4f8)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x103e00260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd0d9a244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e6827e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb0d5a2b2)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11a62d26e)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x129822)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x14d69328a)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15222414809)) (.fork (leaf 0x1ea1d432835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfedf625e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120810)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17e2ec578ab)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11462126a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xe35bf37c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x147e88288)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2744688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x109e0c416)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1418d2)) (leaf 0x1da3345686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb8d6a236)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x12263d272)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12b8a6)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1566a5290)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 3 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x5d03a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf5de4258)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xbfd782ee)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13b8c6)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xda1ac32863)) (.fork (leaf 0x14224447889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10de14266)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdcdb224a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b4f4)) (leaf 0x1ea3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x102dfe260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xced96242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11862926c)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe75c7250)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14c69128a)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 28 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14620c11803)) (.fork (leaf 0xfa1d432835) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc758723e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13065927a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394568a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1358ba)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xe25bd24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x146685286)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13623c45883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x108e0a264)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd5da4346)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13b66f4dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xb6d66234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x139842)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xee5d5254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x153ea028e)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2102202402803004)) (.fork (leaf 0xf21d439835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x12e8ac)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc357f2fc)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12be50278)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1a22c448889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x107145) (leaf 0x110619430)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdf5b736c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1438d6)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1422741081d)) (.fork (leaf 0x13224444809) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x105603262)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x140850)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb2d5e2ba)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14f69728c)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xffdf825e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcad8e240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xba14426845) (leaf 0x11562326a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe45c1380)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x148e8a512)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2744888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ae0e41a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd9dac248)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13e675282)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a8c4)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf1ddc256)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x149862)) (leaf 0x20238460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5702e)) (.fork (leaf 0x1e61cc31833) (leaf 0x14a864))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf4de2258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11d88a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe615429813) (leaf 0x126e46274)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xba16c2a853)) (.fork (leaf 0x15e27c4788b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xca15422843) (leaf 0x10d613266)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdc5b124a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x140e7a284)) (leaf 0x1ea3cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x104a07) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1025fd260)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xcdd94242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f8ce)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8d3)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11762744c)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe6dc6250)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14be9028a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x11620c05803)) (.fork (leaf 0x1ea1d439835) (leaf 0x14c868))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xc658523e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12f65727a)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2744a893) (leaf 0x2b9))) (.fork (.fork (leaf 0x101147) (leaf 0x111e1c436)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe0dba372)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x145e84286)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x11e23445883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10760740c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xd55a3246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13ae6e4da)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb5d64234)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f637270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x152e9e28e)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x7506a)) (.fork (leaf 0xf21d439865) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc2d7e23c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13c848)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16228448889) (leaf 0x15787e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10fe18268)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xdedb624c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1f63cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x18624c41803) (leaf 0x150870))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x131832)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd1d9c244)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13866927e)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb1d5c2b6)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14685c)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1dc39837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc9d8c240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13365f27c)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17a2ec5a8b3)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xd216424809) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe3dc037e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x148689510)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x10a60d418)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xd8daa248)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13de74282)) (leaf 0x1121ed)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb9d6c236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12363f272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf0dda256)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1576a7290)) (leaf 0x2023e460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(bitC h 53 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x6704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12d8aa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x128e4a276)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224447889) (leaf 0x15687c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdd5b324a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd219431825) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1035ff260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x122814)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13766727e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ea3cc728e3)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13783e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe7dc8250)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14ce9228a)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 23 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12222408809)) (.fork (leaf 0xea1942a835) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12f8ae)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc7d8830e)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13165b27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x63e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x113e2026a)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xe2dbe37a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x144858)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1622b41882d)) (.fork (leaf 0x19626c45883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10960b414)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x124818)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x13be704de)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb7d68236)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12163b272)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xeedd63aa)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148860)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2402803004003004)) (.fork (leaf 0xea1cc32855) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xfb5ef25c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc4581300)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12ce52278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d44e895)) (.fork (leaf 0x16625449883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110e1a432)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdfdb836e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x144e82286)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7a0d416825)) (.fork (leaf 0x19224444809) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x105e04406)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x123816)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x10215d) (leaf 0x139e6c280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11a804)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1388c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xeb5cf252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15069928c)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 45 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x108177) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xcbd9031e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13466127c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba354668c5)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x13683c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1288a0)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14968b514)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x20230440841)) (.fork (leaf 0x15a2744680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1338b6)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12589a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13f677282)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbcd722e2)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x125643274)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x159eac292)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 48 4 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x4e01c)) (.fork (leaf 0x1e61cc31853) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xf45e1258)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11d80a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xe615429843) (leaf 0x126645274)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xde19c27847)) (.fork (leaf 0x15e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10ce12422)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1428d4)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1540e815)) (.fork (leaf 0x102a03) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x101dfc260)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xcd593242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e624c2)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee39c6b8c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11762726c)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe65c5388)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1458da)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xea1cc2a835) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xfbdf03de)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11f88e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13d84a)) (leaf 0x1ea3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1aa2644a893) (leaf 0x2b7))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x111e1c268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe0dba24c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x145683504)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x620bc1682b)) (.fork (leaf 0x1922a444809) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x107607262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xd4da2246)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13ae6e280)) (leaf 0x1111e9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb5563234)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11ee36270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xecdd2254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1478de)) (leaf 0x2023f47d8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 51 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x72064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11e88c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12a64d276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023f44087d)) (.fork (leaf 0x1a224446889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1348b8)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x12689c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142e7e284)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x103e003fe)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd159b244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x137e684ce)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb155b2b4)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1298a2)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14d693524)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19222424809)) (.fork (leaf 0xf21dc39837) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xfedf63ea)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x120890)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xd214424809) (leaf 0x114621440)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe3dc024e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x148689288)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x153876))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x10a60d264)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xd85a9248)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13d673282)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb956b236)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x122e3e272)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf05d9256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x108a0f) (leaf 0x156ea6290)) (leaf 0x2023f47c881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 40 3 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 124, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x6604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12d82a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc05792f0)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128649276)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xde1ac33863)) (.fork (leaf 0x16224447889) (leaf 0x185703604))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10de14426)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdcdb2362)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xd219431845) (leaf 0x141e7c284)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x102dfe3fa)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcf597242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c728e3)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x118e2a26c)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe75c738c)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14c691520)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 37 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 44 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18620c21803)) (.fork (leaf 0xfa1d42a835) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12f82e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x130e5a27a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2744c895) (leaf 0x2bf))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11361f26a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe2dbe24e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x146685508)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xde1ac1782b)) (.fork (leaf 0x19623c45883) (leaf 0x152874))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10960b264)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd65a5348)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13be70280)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x11b806)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1398c2)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xee5d53a8)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1546a128e)) (leaf 0x2023fc7e881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1d439835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xfadee25c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc3d802fe)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c651278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x12e25449883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x110e1a268)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdfdb824c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x144681286)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14227c1081f)) (.fork (leaf 0x15224444809) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x105e04262)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd2d9e33a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1408d0)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb355f2bc)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x138840)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14fe9828c)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xda1341680d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xffdf83ee)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xcb58f240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e604be)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63cc5d8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x128820)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14968b288)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2b44e88d) (leaf 0x154878))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x133836)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12581a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13ee76282)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb615429843) (leaf 0x124e42274)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf25dd256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1498e2)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x5b036)) (.fork (leaf 0x1e61cc29833) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf55e3258)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbf57723a)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13b846)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x20238440861)) (.fork (leaf 0x12223c46889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10d613424)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdc5b1360)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14167b284)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xea1541a815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1025fd3f8)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xce595242)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13666527e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8d3)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x117e2826c)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe6dc638a)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14be9051e)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12620c09803)) (.fork (leaf 0xf21d432835) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc6d8623e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12fe5827a)) (leaf 0x1ca31452865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1aa2744a893) (leaf 0x2bb))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13583a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12789e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x145e84506)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xda1ac1682b)) (.fork (leaf 0x13623445883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1328b4)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xd5da4246)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xb6565234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11fe38270)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xeddd4254)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15369f28e)) (leaf 0x2023fc7d8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x79072)) (.fork (leaf 0xf21d439855) (leaf 0x14b866))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc357f23c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13c8c8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1a228448889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x103145) (leaf 0x110619268)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xdf5b724c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x143856)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x18628c41803) (leaf 0x1508f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1318b2)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd1d9c336)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1386694d0)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb255d2b8)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xe9dcc252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1468dc)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xba1340e80d)) (.fork (leaf 0xee1cc33837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xff5f73ec)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xca58d240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f4bc)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5b8b3)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114e22442)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe45c124e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x148e8a288)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2744888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x10ae0e264)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0xd95ab248)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13de744e6)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xba56d236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a844)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xf15db256)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x157ea8290)) (leaf 0x2023c460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x6a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf75e725a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xc157b2f4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12964b276)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c440871)) (.fork (leaf 0x14224446889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e615428)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdd5b3364)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x14267d284)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba16c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1035ff3fc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x122894)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1376674cc)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee3cc738e3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1378be)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe7dc838e)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14ce92522)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 44 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1322240c809)) (.fork (leaf 0x1ea1d432855) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfe5f525e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc8589310)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13e84c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb212422809) (leaf 0x113e2043e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe35bf24e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1448d8)) (leaf 0x1f23d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1622bc1882f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x109e0c264)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x124898)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x141852)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb8569236)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121e3c272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12b826)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1488e0)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x640a813024043084)) (.fork (leaf 0xea1cc32835) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xc4d82302)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12d653278)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3544e895)) (.fork (leaf 0x13625c49883) (leaf 0x2b3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11161b268)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe05b924c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x144e82502)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15a29416825)) (.fork (leaf 0x15226444809) (leaf 0x151872))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x106605262)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x123896)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13a66d280)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11de34270)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x150e9a28c)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 42 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021e43b875) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x121812)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da394668c5)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x149e8c288)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba15426845)) (.fork (leaf 0x19a2744680d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13f6774ec)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbd5732e4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x125643484)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12c8a8)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x15a6ad292)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 40 7 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399636d8dc29cc713fc4014e618a821c742954e5f900a160c456857c9cbb03ec07e8dc09cb71f344084e598d421a946df4e5786f61c644094e55901e1adc6cc86ba9ca70bfc17d8dbc9ca30c141818dbc9c9f0b9c1768dc09c9b32746564e0b9c162bd2725ce0b15e539267058af09c8f382c5774e459c162bb26f2cde51411390e6f28a069c8337945024e3f9bca280a71ecde5140137c66f889fa9c7737c44fc4e399be227da71bcdf113e938d66f889f29bc7378c4ee4e339bc6276a718cde313b138be6f189d69c5b378c4ea4e2b9c0a2732714cdef12ed389e6f789749c4b37bc4b94e239bde25c2710cdfb12a937d66fa89449c3f37d44a14df79bee24da6f5cdf7126937fe4938dff1bd6246270ecdff1229386e3ff82a29c330a3c33188129c2f1a8c4084e158a761602709c5170a32208a708c6590ea219fa707cb071612383633588109c172ba46e58aea9c1306544024cd390160b1c66982ce9bcf25344a78de1896601d44074de393a237244e94df193de27c46f6c547100a04ec2a488069bd3277c42f89e09bcb27f46e889fe9be7139405888089c0726f44dd899110b2264a703c0e1134d381670289b7134e37e47028dfd1bde26dc703896712ee26247028def1bf626dc70389b9133e26844c88993130a25d470189649bf325ec42b897c9c0f269c4ae884b12bd38167028e071bde25e46fe896b1bf2256c6fa894b1be637946f48ded1be2378c6f08cab1952236a6f0cde111d1378e6f188f69be337c44804ded9bda243a6f4cde9123d37966f2892e9be737cc49e4e079bde37f46fd8df51bee26344c7897b12fa25dc4b3896912ba255c4a289371c0e37ac6f389171232244c4838d471209381e49380e5124138166f78dfd1bf6268c4d28991132638044c4897712d2380e4aa894d108a253a700c993132225ec428897c9bff37fc4818dc5120937fe6f389069bdf25b46e7896e9bfb37ec6fc89589bf737ec6fe8def1bd6379c494892b1246245c48c8913120e35144824dfd9bee24e26fdcdf5128d37e66fc8df71be624ea6fccdf5129137de4988dcd126537d649f8dc7128137ce6f28def125937966f48de5123937a66f68de9121937b66f88ded11fd37c66f88df31952329c46c4df39bc2239a6f8cde311e937be6f28deb123537966f48de5121537a66f68de911f937b66f68def194e329446b4def9bc223926f6cde311e537ae6f28de7121137966f48de511f537a66f48deb194a328c46a4deb9bc2238a6f4cde311e1379e6f288f91bce37a46508c9f11a137a66f088de9bcf378c4764de59bca379c6518ca111a5379e6f088e09bcb23bc6f1c7ff11d537863fd88dc9bbf002444a800a9bbb0024449800a9bb70024448800a9bb30024447800a9baf0024443800a9bab002443e800a9ba7001441980069ba3001441880069b9f001441780069b9b001441680069b97000441580029b93000441480029b8f000441380029b8b000441280029b8720043fe881e9b831ffc3fd881c9b7f1ff4400881a9b7b1fec3ff88189b77002c3fc80089b73002c3fb80089b6f002c3fa80089b6b002c3f980089b67002c3f880089b63002c3f780089b5f002c3f680089b5b002c3f580089b571f9c0054da98fc6002a6d3c77d00153696384800a9b471c1c0054da18cfa001a6cfc67b000d367633c80069b3719dc0034d998cea001a6cbc673000d365633880069b2719bc0034d918cda001a6c7c64b0005363632480029b17191c0014d898c86002a6c3c557000d36162aa80069b07154c0034d818aa2001a6bfc54f000d35f62a680069af7152c0034d7989ae001a6bbc4d5000d35d626980069ae713440034d71899e001a6b7c4cd000d35b626580069ad713240034d69898e001a6b3c49f0005359624e80029ac7126c0014d618932001a6afc497000d357624a80069ab7124c0034d598922001a6abc48f000d355624680069aa7122c0034d518912001a6a7c487000d353623680029a9711ac0014d4988d2000a6a3c4670005351623280029a87001c23180049a83001c23080049a7f001c22f80049a7b001c22e80049a77001c22d80049a73001c22c80049a6f000c22b80009a6b000c22a80009a67000c22980009a63000c22880009a5f000c22780009a5b000c22680009a5711240044d2988820022693c43f001134961fb80089a470fd40044d2186da002268fc36b0011347615a80049a370acc0024d198562001268bc2af0009345615680049a270aac0024d1185520012687c2a70009343613b80009a1709d40004d0984e60002683c2710001341613780009a0705240024d01828e001267fc145000933f60a1800499f705040024cf9822e000267bc115000133d6089800099e704440004cf1811a0012677c08b000933b6044800499d7021c0024ce9810a0012673c08300093396040800499c701fc0024ce180ca000266fc06300013376030800099b7017c0004cd980ba001266bc05b0009335602c800499a7015c0024cd180aa0012667c0530009333602880049997013c0024cc9809a0012663c025000133160028023000d330e0028021000d3306002801f000d32fe002801d000d32f6002801b000d32ee0028019000d32e60008017000532de0008015000532d60008013000532ce0008011000532c6000800f000532be000800d0005) (ReplayFast.packedGroup 6 0x2a845488a93150a21ec53e4fc38ba6201a7e0c333109e0cf27dfc2cb10153ef631b860e9f770fb44064fb990160b3c41b82ca9f6f399c2094fb5815e08fa7d9c19d10093ec6409828b085a0e4a7d7c6d90daa208a7d6c80301b620dc06c4fab8d46203a7d4c34106be0cf26ffc80902ae091411e4e2b87d605441e24e079c0e09ac31d88049c0f09944044e019012092c77d4def9012092c11b8dfd83a607446de4ecd9d9a205a6fdc8050a8a3ca2702c1571df5389e0968f2c9c53202c6ab8d5f0d19378e19486dd101d37c6170880c9bcb37142374de996b20be45ad4fa59f4a37a46f28df11c6627b46f18e291c4e38146fd8dfd1bde27344dd89cf12f63804703897d12f626f44dd894d129e02dc27588029c0f25544b48e0712f626ec06f895c9c0f25dc4b289751316267c70389b29c4f389c4c28e2b1c06266a714ce2b1c0638a44cf89b51c0a273a6f4cf99142d3e965148a271f4a37a450c4fa59c6627a471d8e431bef3e6450a4e339c6637dc6fa89b51f4a38a44d04df7939637d44d789a7139226f442d89ba9beb3e944ce899b1c023e9e71289809f4b389471389869c4b38947d28fa71bea37dc7d18dfe9f4f379c4a94fa59f26258a7d1c9211e4a248a7d0cadb1baa2b727cfcb151ba62c5a7afcbe106ce2f8a7cecf9d1ebe204c621876b18813e764058c4107be310a7afcc411e56310a759ceb318da3d7c6354eb390263acc6368f6718d53ace75988169c4332346ee8c8e9f3732546ef8c969c53389c4c58e291f2637f44b34e279c4e3e6c6f38e209f373e4c4b24de7929a379c4018073129d3e665058a0d02b620527cbc8070a8a18c42ed4f959522089c5494f9392ba3a044af4f91937626f4292851f1b853e3e40385450c623a2267dc805032a33ec0cc4f8d9b9e37027c5c377050a0e6a7c4c65b0d7d3e1e29d857e9f0b1bdc37888229f07372c14182789f0312ac2e84f1190060d441a38f111cd93dfe61283ab184d3df626d84dd1b7d3dee402857d1ede3de66b08dc29eef203c7b988c70d793dd6409872f11821cc27b9c6b5101d3dc60d888209edf20147948d7b0af93db640b879f118e1e9a7b5c20d100d3da640a83e507853d9e2108f659ebe204a7b1c40d102d3d864068e4f1b8200fc7434f5f8f72109440b4f5d8a1e370a7adc0af06ca0cda7acc1b5036e36f27abc7b50e1a1ea27aac82104b6083c1044f53902a0f540a983bc9ea313f44014f4f908e07827a6c211024e078a7a5c1b700cd3d2640983cf06ee0e4a7a3c3a5074e37027a2c09b013e36f27a1c389070e36f27a0c6970d3e370a79fc80f0d76230435e4f3d9c9e0b2279dc6b7101d3ce6395881299fb08141048cfd1e6f084c6e04f358a42148c4114f338ea61d3c3a687511b86146c28e88229e6330943aa8c269e5f16544114f2d83ba21040f04f2b87a22052794c57910093c9e1de88149e4b012c4064e579cae0ef2791cdc31ba63972790c5270a52208a78fc4a709ed3c76402880d1dae0fac75c82dd032a344467d8dc09e3715046df4d6b901218946b54eb398d631b475987bd101d3c662f685e710453c5e2c0889b0afd3c5637286e11b8535ae404855d09be18dc7534e9d885a0c6277ec8031dfa3a746b48d6b09e93c4e36688109e2312b44074f0f85be2032786ca4514b53c2e5488217152539ee2ad8e7a9e1319a4783c6d311461b32782c8090aba1862781c81507020f947784f018d7e203a77fc77b1de53a361ba8e8c9dfb200c6bb8d7309e93bee11b88089df3109c0f04ef78762208277ac52d0a553bce40a83bb11120efa778c3bb10293bbe62a8dd918ad3bb643b82369dd719a439f4ee9984a309c3ad875d1b853a6e3128e9a9dcf370c32b86be9dcb21240784ee38f4622ec3d44ee1866e22141994e999d32205276fcb7d17253b765f68dd717dd3b4e63b8ed29db717744034ed986ea102a76bc80d07d60b7a76ac6b10665376e6ed8c809da7376c63f4ed18e9e1d344114ecf8f961f1c4114ebb86e63aea766c41110ea1022765c80b1b36367c3464ec9901208e44398e8a9d8f200c31284df09f13b164058d911b261a32761c2910cc2204a6cccd751b32370a755ceab100d3b0626d84a09b3b14cc6e14d99901636646ce868c9d7f169c2954ebd8846103275dc817086e3a32754c7d51d5136666ba8d989d7320141f58e729d6f161c2c588229d6b30941d48c269d6731ac2178c6c9bb731ec6ed8c7c9d63151439f4eaf8b7e16f46df4ead9ce21e7a755c7cf1d5315142e94e9f8d5e3a7a753c61311761862752c5bb0b7236fa751c54510093a8640481cb1d153a7e3568dbe9d3b201c2ee88b90ba93a6e404862d038208da74cc7690ee2204c1ba83bc9d2f15e4457857a9c37383470d4e958e020cda749c39511020e5a746c81703723a326cccd991b853a4632e87b50e553a3e11c88089cab39544074e8d883e103a745c23510113a2640385b50f9e174a743c80d1d0a220c16f4e8585c62032741c5b5102d3a0603e8807098a204273fc8070fa2174a73ec59f0b42399273dc8050a8215e273cc8110cd21b2a73bc6d111861b3a73ac55b1cc139ce0cc88049ce31c6c38e8dbe9cdf1f3440b4d8f9b1e36fc38f871d0e22205c409841d081539b627d88029cd710e43ed88069ccb1b5c7324e69869e0cd4733c307061236f272ace550d76)) (q (ReplayFast.packedGroup 6 0x44065aa8b6aa1ff2d5c5b650fd9c5e2d02705cab91c1543ee55d8e0aa1f32a3c55150f7951a2a8a87aca8f154943ce5318a76a1e3299453c4fa59f4a294a877cfa514a138964d58e3c9c6738cc71289829c6725fc4cc4e4d990a3932718cc831c9938ee6428c889c87320c64450eda1da28ea6fbd0ed14713e968768fa5147938fe71f8a20a1db43b46fb8e431c7638c471989eaa1db38fc51250eb9c7e288a726cc871c99376e63c8dda9d6731a475950e998ce3aca7f2cc651fc9439e6318fe49ddf30fc77750e5987a3bba7d1cc3b1f453d7e61c8fa29c3b30dc70e4deb97be37aa70fcbdd1c3d3b765ed8edd1ebe2f9a76ecedd17e5438e5d890e19736437e5c290dd96e6436e5ae90d9968e383e7e38b329c5f2c147174e37960638da71ccb011c713e7e57e8e409f8f39147e38f9f15f6383c5854f9f9f3e2c627e3cb231649382e5658e0a9c972b247254e49958e39227d0cac31c8d391686b8e451f422b047e38ad09f433e8456f50d79556435654a90d394fe434653490cf94b243365218e2d945e38d67cc8a1a9c7b27047c94f999f3a3e6471e8e3513c626fc7164f999f32283a7cec9a91c4325fc4ca4e239226388a7cdc9111c4539367268f9b1c42324a7cdcf9b193539367268f9d1c4232427cecf9b19313bbe7778c531f3a3122777ceef18b93e8e7d18c511f3a311a7d1ceef18b5387670e8c4f1f3a311270eceef18b137ae6f58f5f17d537ae76e8bf69c3f387c7af8be89c3f3b745fa4de79bce3d7c5f24de79dba2fc2717ce2f1bce383c5894de79f3e2c82717cb23165938de71b8e2f1c1e2c42717cf9f163d38de5918b2a9c7338e471b8e0f161d38de7cf8b1c9c732c8c5944e419c8238e47078b0c9c733e7c58d4e4196462c9a705ce0b1c823f1c56c4e419f422b9a725ce4b1c823f1c56b4e419f422b92724ce491c823f1c56a4e419f422b8a723ce471c823f1c5694e419f422b8271fce3f1c8238c44f38e389c7f3e645094f939f2638fc71b8e2f13c93e4e7cc8a109c47388c7c98de71c3e37ac70e8fa2a19711f401c8802a1930dec3898812a18f312c7dd8c4ca18b1c5c29785ad2071430e5eb835117a943061b4880c9e5f1b6436a8f2f1cc933f667e88069e97371c03d8f4aa17f37240ae8135023142f6122812b03c142ee40481571c013f661a58fd8a1730d2c40787b51fb142de6e384a309413e1e40285851f0d3c461a78f109e67371c048807b00cd3d3e10881271e9e3d3277acdc91de93d5e7ab88169e6b1d343a78f351e653c7e40184e11e3d39ee73d8804a16b371c7604e119ba63842730cdc91cc139d66e48e74a167200c27c889f1cc542c64048efb10d208ea857c8131a2a346c1ca50ad831221740c550ab881e205a772cee501e93a4e74988129d4f3a9c40450a99b9e023a853c583100942962078816a147102440b50a18822205a84fc5db100d42762eb8806a137176440350998baa201a6eacdd50c89425e2bf8804a12b160440250938632203a848cdcb0c99423e3968812a11b374c33f4ddd9bba111a845c0d91005422627b8802a10f13d4401508589f2200a841c615101142063088808a0ff373c26c507d8d7a203a83dc6d3102141e635c880ea0ef37b43ff813ca0eb372c13c50738d76203a838cdd70e1541be348880aa0db0e4c409506b9b920462834c31b101d419e18e880ea0cb0c8440750639bae0dba830c31f101d417e6e88558a0bb371c033505b81b6200a82cc0d51005415e06b8802a0ab0b1c40550539b8a009a828c19b1009413e6e982b6a09b0e64409504b8722204a824c3951025411e1cb8812a08b37440a550439bb20fe2820c197100940fe1de8814a07b0f0440a503b877e205281ccdc90a5540de1038806a06b375413650338416201a818c2cf101540be166880aa05b0b24405502b87862052814c72f1025409e3988812a04b1a3440550238e66204a810c68f1015407e6ee87e4a03b0b94406501b85ba203280cc7a3102d405e3d388169bbf377c3f450158f3e205a809c617101140463948812a01f1ea440b500d8f4a205a805c7a1102d40262058816a00f08ec4045003847a202273bce77102140166e384a09bf318644044fa78c2620226fac60f10113f8e6ef844a9c6338c47f189c5137a26ec6fa8fe3138a380c4dd89bd138e14544d389ab132e3e9c4bd8df312f937d608188029fc73f8c6fa89a71bf240147f190031f4e26644bf8e231f26379c70f8deb1f4638744888839122540167f188031326265c8018fa69bf326444cb8df91f4d400e4bd809912f940060d98fff84be08fa7fecbad1e2a2eba7fdc8090c2222c430a4ff9902e1f3c2da8f6c9fef02b40548dbc9feb0d5419b4ff3900a057409a8e089d8f200c23d8ec69fe328fc2c68a409d233a444094fef86f236f27f6cddf0895385640285851c293fae4028e5f1ede16246e14fe98dd21bb44114fe7878220527d1cfa3124937d66fa89ae9d673acc6384fe59d6631ba7f1cdf51361379e6f389509f273e4c4b04fe1901e197437d86b69fbf15ec4024fdd83be21840f14fdb87de0f8c4104fd9901e0d3c1aa880b1faf197435f4d038252340c0f04fd596b20bbc5ad4fd3952217945494fd1975a1b745d74fcf90160b1c68a82c89f9b394c1a5833a9f97166c0d78dc31f93374c6e04fc7959e381c5664fc5953e) (ReplayFast.packedGroup 6 0x352c6fd524da0f222f4839524b8d521aac6df51f58f6a47d2924c09701e5491e40a83eb02c63bc2922ca91044a2a4a921c8170b6a1f4480a524189763c4a91fc8070f9e151484f523d937a14544dd523b8e1a451c81350079012097c04a9006a4730f540ab9237a07e222c81d523585d20bac4104de19c320c5c6f08f3aa46701c40398f3aa46301b410981e2a3cf10b48f3522f90123e9c80984e91d5d48b65a2880d16ce2da4915cfd5169a48a65978b38a3632d8c5b28fd5165e391a8d9d0c7183e47a488d90e91ebe48966ed90e71da648927d2d09911663f0a858c0a3048e42c2877ce2321de3e948ed8a2a9f4b37dc7d24f9b902a2fe48648bfa9c47277c09689e0a18f431c40a51a5a34a388c8f1880308fe3e6a8d2c80b1f3600ec71151afa35e203c8d291b31015430e5eb8bd5244e430c8d8880aa44f48044015225991639328c1d183101d488e04a8155242948860ab83e50789487e7f88a18a43b00ac1e7921b8256061a90cc8050a72164c84a5217937a040c4dd4d979b2e1d1a90ac045242700ac82952119006143c23c9185113a4212907c5110a26208a8c2d185100548364078e1909623cea905c89f1e0142d625e90b4a41320240b0920784c63b22902c76b1e56204a901c29f20e94806900870106ae202a900c6fd101d47fe01790529d2f3a5c4024d979b2e1cfa8fec8090496055c74751fb902a055c8fcc3cf207d47de6808dc0a3eb1c3480c51f38f9a47628f8c4c30bbd47be17a8dc0a3db10dc20951eb8b0a370a8f4cc2d185e3ad460b8c1aa3cf01c48e151e5983630a27c9ca910bde2a4a701cff1145a438a719ce331c063e4a8f1cf9b0072388a8f0cb6323bf2ce45a651dd984a1d7c61351db947e069452051d9902239947838e770cce12e46e151d7900a14ec3a38d8521293c1e7838810a3ab302c60d51d38be6370a8e8c80f1c321fec14a51cf9c8638c28d6c8051bf615148d651cd947e166c52051cb94ce29ba8e4c805100e14e484a8d831db5471e40288070a72427c6c19094a38b35b46e151c38256076a8e0c41f082546fe54885f3152546f66b78d6920e546ee09590469aeb3c046ba8f3aa37306f40df8dbca36f2e0c5c551b5947e164c52051b395ee3b0c57c51b197aa44c45eb51af95ee386457c51ad9aa642528d5c5350ea6404281cd0391b7d46a65d28bbaa34f35846aa90a69ef734f469c8d551ef5469657b916715f1468e1f2902aa343011c89e519f854241d2750c25f1d4146766918820a3370d2c19a5199981e465e60e8c2ca32b0d947e04de39bc637028c9d0e51ebe376c8738e431da638c28c8c5e31b85463e2ad855f1b7d46365378a84a283450440a518b895240126c0cf391b02408a8c4c8091d1621948035187900e14e42f0909e9afb361c6be909e9dcf203c72a8e65095e3b9a8c2c4790a1e3d428c1ce651b86195c83e5181902a055c8bfc815079e3c9a8bec423201145ee1e78e2aa2f3203c32e87c51e7545c68b88814a2ef12fc802517587c20f128b9c8030df211ec40184b10c5642228b8c16107d63bc28b7c3e1078e40aa6adc8070a8a130c3ea8fc29ecb10c47b24d5f9abe356c842514d9026451c8a6516d901e1f147f0516b8c3e3c128b4c09d014236f28b3ce19051a203a8b2c80b07aa00dc82a51639f7640ea8b0d0c922b5457e2b481571be93d9e3da88171ece06e47b14de588e637928aec5670aca36fa8add141100a45662b4903ea2af054c6de515584ba08fa8a9c5630ac236fa8a8c8130f8a19748474ef58ac23bd28a7c803095a1434736514d9026408c81386590a6a370a8a5c70f0e2236fa8a4c247014606cc11f51478ea21d4c6e15145896a42da8a1cde11005450681f886b20553fbe1bb8feea27f0a0483a513d805602840a79052a277205c21181c71ec544e60d081a31b8144de1278121030d44d63868e57079a204a899c4e7200944c61ac86fb101d44be38a87171b7d36366c58d8d0e7d386670c865f101544b611281d89ed30f3440a83711ed144ae34b82ef101544a6401905b1086415a893cc091831379e5fe8bd91bcd44965d98bc4a2472e1c5d15121970e2e72867cb5f16e9435e7e38b489c8f2cd45a44f9f966a2d3a7d0cfa11f3d391654b8aac9c832a5c55950d5a19a2a0286cca6b150143765358a869c5b38b452d4f999f3228da86fca1d146d43867cc8a30a1c7287451850dba1b6438c5e350dba1b643845da50dba1b6437c5cf50dba1b643745c450db9c1e436c5bb4e0f9c1e43645b04e0f9f8e383c5a54fc79f8e43547208e4515fd3f1e7e38b36a1ab435472390d71589435686990d5155d434e86890d31531434686690d11505433686690cf14d9433671690cd14b93d5643a841b100e10647aa4e2d9c6a38b45234e359f3238d45194f999c7a3e6450f511f9b8a01140134fcb8b26069c7e5511d9012159c31b84e90c1d3afe2b287111b9215042978ebe9d831abc2528dc70b5e12fc7604eb38fba1d8a710c3f305313e76222813e9c4b110c1ae4e339c6638927c9ce3313563e4c7ce89c29c7b38cc71e8e2113593bbe7778eb2a1d33bbc87450e5a1ca43a288dcc23186544666108c32a22f308c6185115984230c2889cc03182944466018c12a21f2f446f5510d97562f02885cba9178144265d58bbea20f2ea45df510596fa2e52881cb7f1725))) (q (q (ReplayFast.packedGroup 6 0x28ac87153499012028c1258eed90123bb47475347a0e649349a2c35110154d0e1b28ee09d433a844045341901209148dc8efa9cf320443568e78a67f2edc5dc8fd11732448299ec6b110214cee32d920aa67320447328dc30cce41ea99bc34d10414cd6404824701463bea999c347067938be7178802a663201431f8dfa9c5f12b42868f50a1b7078442381e2a0cb20240579208a0c3203c830884720c9388e2158ddca34b202477d8853200543d63198df4a1f343e487a8a9115262a2453e887b14f535c68428d71211138e612381c1047d496e5ac8b5b1faa1a7440550c3a186496a6f5cdeb24b544466f591109c93392471c4df79bee2932889d0ed149d496e92d9112a35f496c6084edd9dba2ecc5e54f9b9f3646bc8d28e2321b538de71b91af1c5e2d0a997ce37167d497671b8b3c9dbb3b7492e4e1f979e387a983c0b3260d4a5e7dd88149d0f3a1c94b532d901a1d1c3a1877b1c1a0b72980cd3b260142463329090a31734cc8c5523ba476204a8aac247014605848aa53198df24c62870c8090c6e438290ac093242948e691c8814a3eb47d440b516ba2d620228add15b102944ce2d484a922654cae7dd83c2a5df010c977528b876a4a2a926d24d101d3da67b48814a653459c3fd8292a1bf43ac86f532780f203ca7d2cfa5100d4c963e6900ea64703d442980eea6431eec806531f8fa2403298ec383070a36f298dc8171e86402298cc4b126294c5e3da8816a62b19743e286c0a62704ac0ec53118cba202a987c8170d461f348fa530d879a40fa901c38324054c2e5e68e1ea6034c044095309849209044105307816a36f2982c6a3102d4c0e05180dca603451c29a908ea5ff1be482a52fd8ea2199c3a152fb9b2e370a97cd23520614bde1be837f1b794bd61b2833ea0bb02cc82e52f3814e02ac6de4df3814a37cc40152f1a1864442977c093029e484a976ca2b14694bae71a925f1e1a476c51552e5a5ca20447e8880e99cf03cc41f80f699c7338c67381dea5d32edc678d25d17923b72676cced19e2077a674cce919de077a8f5c58923d54b9e2d985b11b7d4b965d6832d175d4b8e4de810713754b867d388b7210142468a5864f21214b7e5ad8b5905ee2032892d1251f354b76404855d0c62404a96dcb310d122cba96ccc0718154b5e4048df5114e404a96ac1030a3e200a969c25f01e5462e72c918aa5a32dc41808b6e99d7076c67581e0a59f201c53d8fd3259b2a1454d52cb885a01c40f252699006264c9345199a4b64662964cc2d1ebd4b1e40987b720453cde1088f36a58b0bf42118412a58720142c2853921293aa675488069cff201c26085bb1cfd3f165508fc514f62a12960c70d257f451c3a352bd8f9a3d5a95dc28105a13bde7c991bf1b853dfe6128c271efe3bda816c80b1f7e21fc81652b990160f3479e52b7835206b4410528b876637043ad928aa56b496c607529182a64a42959c3eb1c114ac63118767203d4abe43f9066a55b12b46e152ab81da213407752a9825a4042953c58d1cbd38662da87d10f55459e8b38e1910154a963198fc2a547012476b5293a526204a950c749115a1d0a78ec8051e3a2034402804107d63c3c66c8eb8a53f0f3c836529d807e3b9294dc8130f6a1c3494951bd901e46f485b52998c4212c4844514380e6450a948c3d525214a5e7878e851f76383439f52958b561eec3d55293a11e22a48115291806e061a79ecf3d10154a3e09281daa51b41ac1cf9046a51737346e152899d023e3a943c669212140de3db87aaa067201c8198849206d41464029051107a3eca942c1212507093c0ed4f1d80923c72940c25703b549fe703909ea4fb099c704527b8e1a1f343d5527984a604846685277901e419c832806b050236f2672c0f119ca03b293ac34b06020cd28bac3c722e949ce51f8a41034e06bc6e04f5d8a1a3d7267fc1db19fe077a938c80b050e40c2937c0ff02022082936c76d20753b6640b841d1db144ee6778ce903b13ab640b87cf1d5949ae40b926b071244ec7a1526b902e108c85290a1038a394289dce51227549a690b8e3ca4cf107c8f64de79ca6466a887c097015e200c6f98df8a3271bd437f88229c5b203c3dd920ca417203c9059078a1c3137c6fc51e39c4628ac40191e3132643844028f0d243e38b271fce23145a201450c91db1c7e28d452450c7a18e464a861d0c3221d3e6e7cd90c31bcd38768638e1c9dbb430c76e50eb9c4643aa7d0d1af1f413f1e71191af234a3f1c5a74e39a35e38e2869ce23234a434c5594e37a35e38da87ed1af21f937de7118df6a4cb388c71f4f99a34a388c7cc50ed9c4643b286bd1a51c4646bc86b50d59c46469486a50d19c4646948684e0fa34a388c8d78e0f16e9498e8d28e2321c149868d28e2321a62ab292fce23234a38b271ace23234a38d271ece23234a38f2719ce23234a38ca866ce23234a433454350f3a1de43ca878d0ef21e1439686390e49ddf431c77750e9a18e43a27d1d0c71f453d7e8638f5ea2273e6c88951119f36444270fd0c31c3d37ae8618bd31bd549767cd8bfea4b73e6c600525989c2138c6df4ec38dfe407a70cce191d86203a92bc13720d533460c38cd103193ef67de8808a4ab055c40a524b901e36fc92586511e75494e0b381691b7949467858a9ea49f16c42d988050c6215146c68dbf22ba) (ReplayFast.packedGroup 6 0x31d2878cb6f21e22dbc40886a716e143c6407830116e14a5e5458fc4a5474a8c40652d19cda2264731507b9be60d947705413844a08846e053f3901e195c9f24d9194aa4f6c52b5251900e29f45449250a7b7070c40485b70376201a92ad0c924a94f8e051834f06693b6640b82fd1db14f869f093e3101544ae5ac912b16b5503ea0793db102d4f864078fc1067a200c1a893e0a81f503c4078d910d462042826d04d10c2412299ccf371fb936466c88d95281e3c04905880306aa203c6a08d3d1a864ce486093f2a26344c4405506f90161be4837540f902a503c9ed8816a81f503c42a940f282641ec6cf88110cce350469e92a1228e301c4098b9725a22f0c5ad8d95175e4a5c0dd8a5518ea3ba460b833d1f820d1c4c88b2f27b638f462f90eb22262984878900f0d461ab45c194170b5616d47578a6714fa37147858a7315122d1487b8a9f21f630d487e91011dbe441c9789115218e30b460e92b526162eec5d28b8f16f62d9c5a8925d27662ad455380b31fde47eaa0bc8110cce503c6a08d3d2542451c4098809016a02cc7f791faa82b0b548185413917602bc404507ba67a0bf480788bb015e2022a07c8110cce3654a07933d20f6430477054118c6e48baa07c33306ca2032816c03505da40b279ec0351e79503695a8c1ca817204c3a89022a2af05648ab54099c8e501e7228fa0a573202c6e080332571501601d9088a8074484892529390261d449494d9f9b26367c9505401a7d249cc97192eaa313202412f80af23114ffe20f81e0a7fb097c0ab824b012a08fa9fdc12b27f536861ba841f237536566ca8da125414fee1279230a7f306440c653f79022199c9508da11e0d4fd61b293f3812e0cda9f8c365012e0cea9f7d39120754fb61858332a17f049485f53eba4020cf271ed3e91c7a49a29f4c97b1be625f26cdca71150a4e5a6c8cd911b364a829f3d25d16a14f9640786f927c14f8e407833d1f821bec40193e189623dca9edd3db254220546a08d3d228e1d6c409841f06ea46ea9efd26f1dc946ee40983cf23754f761a5809706714f6e3338810a7b3169c2d48dbea52f4a5c950866710214f4e727821b246948f609481dc9c7b38f4719923d134d4a5e40385451b2e4a5c40a8d3d1a82451c6d08d9b10264f4c2da880902ae3bca9ebc80f066e0ccc37d933d1e014f4e40a881706ea3bc49e988171a8234f46a185b7083e402417e880f06164ce4780920b2182200c04b8ff4a7a720240b481671cce107c9e953d5902a0dd48c053d383864022837c47320dd4f460ab93cf87aa40ea9e6d14300e241e29e5c2530bea4692665c0351996062a9e4c74511861d1a79cc12d02563ce29e3cd731e7d4f160ae81631ccd4f0e1af8345066d4f060ac81531ccd356e403863f1ab54efe404824510120704702533786864cda9dec031199606129ddc8090c423fea9dcce4915362ac266accd5199603ba9dbc1b320054ed6091906ca69b164c7ef4e4b901e12c49d74e49a1da39227cdd0ed1f35382e87690f91516382c54f90fd156a44047258edf24ba441c5a892f116ce44545bd934d218d3e868768fa0a76743b472550fba1da43ea9d8d0ed1c15435e87690d69c1f43b470753af901e1eec79d53ad8f5a483a9d5c0ad0086414a862c53f21894ea61e7903ca74f07d40f48fdca74b200c37c847b21114e8e40b87bb0d4640628ccc3eb1de5440e59c8b53274243fc5bd9103171e441c5d292f1177644549859199218d4e865a9922ca73f3f445cc51cb953e3f147e991caa4ff3a3c776927ea73b10b40ed539b9eca1edc0ed50c9a19220529ccc81507aa055c81f51c9900e472445291c6a72f3c2c54d5395902a0f548ad5393883637729c8c3d7240a202a9c6c73f11961d0288dd0ed182e437454d8ab11c922ce45a68b6316f22e2c5d08bb719e246bc60e911b21b239147d08e47219e44848928c0d18364e329c7c63f0a8a177a9c6cc2f1ebe3bbc6ed91cf1da63f9470e938b985230ac7988c07224d4db66128c270eba4db28f7cb5916b637a48f7527b8f6a49ea8d1c8152346219c7815389997232cc7335387a14e42547928fbb20354e1669e8d4123054e0e30d862710454ab6956880ea703374c6e1537f9022399499c84bb1ced495692a8f26a55b4ab472a5331890a4cc299dc80f0dae4cea9bec81507aa055c793536b9a5e34cc2ad852d0a7e4daa9bdc215041e20829bcc07919cd42de25b90b69be3203480e883f1be14dde5ac8f4116b54dd629885e10b0a417a717c8031c5e225c8a753738cae1b9c83e53718a36148477450ed957e094c55e5113a22643b49b78a34a1db43b4526536f947e2904516886f14554db6612928b184d4dae8979038a6d3034c0688184a3370bf48cd5367902614dc32e9159a022232c79c5255a4aa456440453658c6202bc4045363848a02bc0ab90009abb35746e153619eca1ed4833535fa52e3bc29aec0a31dc1495e0da838524ad4d6e038824f03b64d6643881d8a6af3eec1f28746a6ab202c1e6828320a9394640b8e5122f9468e1c091a2a6a7056490a508f9026423c45f90269d1b3a3440b535189ce13a46df50a9901a01241b2901a99c7129c8024ced9b823cdc0378ce999d233b467190a8a69f058411f4dfd9bfa4bdc835534d971e30b45d28c1d17764c2c95a534b9432437c5248a4b23b6)) (q (ReplayFast.packedGroup 6 0x399498c550f8db641f2a86cf0d21b9391686a8f0b1c89542e2428f28aa1335dc7a85505aa0a2022a83cbbb176e4c2c67892b51816307460d8c2d1852440e7af8e1d220554160e59188a11b199c32d908caa07201c3ea84c30c7e54062a28fa49c7f38fca02534ba6965012a24cb65289153fe31892d6a9eb53d454d54fd869e0b42a5ec34706753df67ae8f7d1ea147868f094bca39f302c7af8c1b1dde30a46ed91cea9f726f408589baa1eb4d4487a54a993760434a544ce399c636faa7cc7bb102d53de6e891eea9eb3f4c53e4d919b223e827c6cc25184e3ba41da83b31f1953ce13380eca72f4e5c40354f1a35e3072a77c243047d3646a628e44a9b7264450c94db1e1a374c6c84f83a5ee3e0aa76cb31101620345a28fd5291d355e6ab9088a5171d7494554d59432201451691db29a938064048f451c0153ae40480a31c0153a65a694d6a9cf204c09583d9085241b2a72d41f1e162a6aa0cc0372831538e6e88dc0a917522c40154e1956a4ecaa6fcc6121e14e4e1a69392a7ff04ac9ff548b901600dca4554dd9492501277bd1cd1ded536e4c8880314323c3497591b51f2149c61739270a9b33f2c52054d796c651229f4d2652226511c53a9251252e4b9c53893e929ab438c78654d3838a42d60e38dbca7d338cc9f490b5134d534692e8e4921e1533e0f381e2a09f0b9c82754cd8dde4db2a65cb8121e15286a508c26a993077442e81dea98f3c3453850bd836642f2a62cf0d21b1433e5ac8b5b24b61a644114ed3a83e2a6c786924524e5473e8e78e1d1fcb3f947695409a812433aa61cb3b1699530686c9406a97f2d8ca5ed449171552ee5ac82f516b546c68d89448a8c31ed4a3052fba35a4beaa5cd4531ba63bdaa5bca3f148249cc6e79456a83f29c4a0f54b59ba63e428e2d1c5100952ce7248a711562507e53d92cf150a507aa58cba125d152be5588e48a95b3c345388a84a957528482554a9821e2082817d02f1015529e2148820a94b06cc213821521794be697c880aa72709449c954a3a3c25122817d031107640ba863c813083e04ac1ed92f720d94bee8eb92faa32f445495a9197218d51be12281c128dd52861d983b51b81481e40480af240d527e32e87b51ae952762739144a00302541239000a937025c1b292151cce0ccaa44d4891ccd526616d9212a8ff204424185090a1651fa899c4bf22653e9e31b8fbd116a3e9a86bd0d71c1e433ca4bcfd5165d5096a128812a92b2284773549386a63772a48c43308324292a47ce47219d523636d924ca917202c1a79054a89f513c4095489808a3b940609052a903199ca4052dd901216d496e5487823a508aa42c0791b813dae6f68f6aa01f1f1c8074cd388ee143c8595337842a083c405933719a5520e6e68f36a09b41344094feb9c2a20146e184831fd552063ad8740a8ff399473b547d8cce3c1aa3dc80927b24eeaa3ccf5d216551de32e8f72a483204436d9240a8e716cca3953c98a761d749e44ea1815e3a82a32ca2b28ca20126abcd571cd93bee9ed85b51df60914404547586c20d0c19b51e1968a20344058b311faa4782a39c4c119c551c606980d1030d51be1318fb4a8db094c1228df8a8cb498ca32546ba4020cda912cfa3244945e62589178a8d34bc488a54679e6a450c96854638176518a881ceef1fca440a93dc6a324f547168e38f971b2e47147e154659e1a487c97551b1968a203459d8b4d2361377e3828ddea8c702e40c350b5894e42d2a30c65d1e75517e409865b28155176a18945ba6764ab2a2cc6551e75515e2c9859b1b85495e0909256a8ab142c8ec54539522504c5495451824241aa8bec81705fa45f290cd21925860632822c1332089513e0959268a10f1a8c408524b8df2492aa0ad415067950fe014943e9aa33544843544d8eae1d64411544b8eb6370a7e3d1ad1b85440e6ed8ed3239d4e2e60b8c1b2715439e8738ed2a82f205c20a8433214949a67b287b520d950061298245210136466c89400a7d34fa493450f1a1e2505c881511ba82e43c488d52eb9b224fa49754f9ba1e24fa46c88f9a9c1743c4a0b8e0aa367505c8d951e3a7d236448f150c7a82e431a867d0f1219d43b66c893e921da3f1a869d3e91b22434a882d0f122093b7e8788ede9f334fa47cc50d7a7d2364486b50d5a7d2364486a50d1a7d236448685263a7d2498a930d3e91b22498292fd3e91b22497a71ad3e91c6938ce9f48e329e1b364478650cd9b224fa486650f39b2243ca877cd9121de298c53c4ddba82e376a769d4171da551268788b78a88f364453054059b22297a68dd0f116f5334e8188cd31a363cdaa22d4451016501481854458df2510e23f9088a2f31be48bc54418256107c1cd543f807a414a850c817214221e4804543da11237cc199543b86ca0ccaa1cc2d71dc950de19a943590aa0cf2a02d201280950ce1b280af066550c629d8753279150bea158e66a5f34cdc97c51918bc24642a16c12320d550ae01780ad223d50a66f980af2105509e01793aaa84b04ac20f906ca64f096c0829326a84704bc8354d299fee0cca8ced049233a41b46949048a2cb202c1a791649c1f364487893e9168a383a912d41721d24892a10cf0b14f5507e54e8a6721b150763da8071101d506e10e88209c833904724541987b6061a9cec12b2739505e4088c730fae) (ReplayFast.packedGroup 6 0x563604b92f4aa17201431b950aa69320240ab9348ab174cbc5a855899772387aac3c1e302d640d2856cfcb215953dea7b9376ab0b096c81a5583849e28fc520817b24623f2a799c1cf1e65540640388050b4618c4a8091872a9255da8c3c8070a7217848c353c7a78e426297cc807100a18c42a295490faa45746fd8d4525f1560640286310ace12146fd5039a2ba40e276dc8a51db555fe0a994509d7b1f347358ebcaafb3fdc97a533786920c541a09336aaf74d8c5535579a28e452c3a350b5900a18c423c91ad22b64e54a83d3912041543e256950eaa3b20142a291ad212a559c6e14f9394f6201c5338a2b1432264471e90e310063e4c402548b937a3c844dd5441895a1b6c360525782a6495a728ce650d861b147284f93a9b643647c95415968a203459d9557169a2cbc7ea94d6aa53055c12281c1207e076c9c88f38a00720240ab93bf10a6400a728c53b271955ce40a91652ae5540640395010faa1514364938caa43168c8c885d0aae72054ab99521101a202c728838707120ee48824e5190160f544018621096240fc7a993c11f42511416982d520ea3fdc19955219022205440583d5101a54845c08b451faa2cc450c9265222643bc5338a7321f2264471e90df07d628ac871940514de2a2c7e290fd22023b7c40195731ca20e1c1c483b92209394672881b91fa220341f28f3110160f54a908b8107d6201460b939307d20f84a948fd5168a299c5e18c3516624e6481f915b154e4f04a7094152aea510492e8351267630145a8941b16ce5544a23948b1e1a442453e955d21b24bc4a579407222a2ce4a768e47169a5124a8e951f2a0d39465338a6f101a0fac40283e510163f545a28b311f76201c53d95490faa1514542938d29ca19a49d9915d24ba2d445b3948b070e0e241dc9104a9173eec40683e50faa0fac4028545271a0fa41f0880b186a0f549cc903f1ea62a9c0ac93c1291639448cf90b49a4709146915577900a1f54318854526fe4e348d6910d8cd2457297cd14b25ce4712728c80d10164e4c7ea8b45166231847288ecd20122e04693841f288e4be460295591e1a5574a578b39169a535c5c58ba7221a55dc5cb8ba0aaef2ef488895131c3e2edc7e88810aaeb3d943da9008aae7205440493bf102a202c9be838707124c1aab8c0b3016a3d0c9cc4f819c8638c2882cff7285644126bbcd771f0155be29d8740aadb20242d186311bf14706333938c9a474bcc7ff54418372510469191c0aad705d4a8d548b9f76201438694310f9a1ed440583d50c6215148d692fd101a522c9e094152a420d449565569894e3cea8c3cedb114a461a967d2cf295d559e2c785911045417640186f908e64a62a67d4cf20b9554e44690089f27501c7c992452aa626f44dd8f910216374ca2955658c424382ab1ce3321c555865a8955f96ce511a8b6cb97224144a617e8ef7868e50da769d4af1e1a557275ec2fd1d795396a728ed315363c346e98ef6a8df0534a37543985aa50e282bcb2f2aad416e82d90572252450c8b654099456201469c91cd26ee4344a04555d94ce29bc86e94e4aab72e9c5dd5559947e06ac52055579f3e51245a28e46aaab299c86894072842498291ac8a120f94f4e9e982192469506e69f8d39255951ce27094729f2b2a445498f952835554e50c940724c246fca6cd4d9147d554651f9457148144161b28e67066537f665c8cb51bf938de40481c126694dce40786f126e54dae69b85b926d542466988d35212143ee87d8e36a7634ec471b50fda1f643f271dd3b121f9376e6ed8e3a9c87376c7214d1b9a364412aa7cd1b1721511e68d8b8e9bef37dca235113a226511a9d9cab7276550165259404a7af3b849eb4f7d9efa200a87ad0f510113e866f9943aa8c351844074cd399a6200a7d3cfa71011527ea4f880ea923524440b502da05a202a9fec1cb27f94f469e88814a70b350c9c2541fa3322052980cd3f2601462e696918aa2ab06cc8aa539387ba4e4a8bcd179101d4f2e9ed93caa5a34b444014da19b42204a77ac5b10e22150c77a54f5a9ea507a722ce451f4155361d683af1cb93dfe7bf93272941552e1a5916ca7bb0bf49ee5549900e16cc26086311d51534655a8ab12766534294ec0fd2539551e2e685cb2499551616a8fc0aa87028442791691cce41d416c833caa8301a4799553f85fa0d2c19a544da89a309aa9ec8030df24a6423993d8aa773fdc9a152a5900e130c95255399e6a41c47685537883e4022a9acbbb172e2e92a99c8031e6a451c25692d0aa630a6c83a4f4b80d63d2aa92d52519e149869308fa0aa5f0d3c9fa5427829e509aa22d445100554b61d783ad1b8154ae314861d1da154a65488a931f2a087497c54a1a9423092a93c757184d540640387d50c62540299bd37b29915116a228fbe9b372a6c72054f5a9ea366a691cd2310160f6c9c981b91a5610cc99b92f9049a4ffaa92cbb71c932e5c5d05521aa42202a846ce65228e42346e150d3a1a639227dac1cb04be3ed2a91ccdb03b54a6694c8802a76f202412293b6aa430bf41a39414aa3f2e345cb8ba0aa3b2e5c5d2551b9e9e108c6765519901a393c6e0829b1d09400e40482450382400aa8bc34b1ca60cd28c4c1b323115256a4a9384aa2b36143a051c3883e470aa89cc17102630147989196aa2319046ef5319a862)))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c9a18333165e2a2c7e28e3b29c252bc5c0840329bd4c66a1881b92632516c17e84231d7a4cdc19e90c123b1516e73286370df206e432e945b2a1e3cfc7b287bf0f82370c84691431ba61a4c6cf8695299239ac3e98213042e3cdc7b38823241e399c30e8dd5005242b2a68c9a726c63fdc1b2910529b62a9c5cb934306662cbc5388e3b170245e42018a8b1f8a557463094d0a9bf4974a6f51c591160e2486488051f76201c2a288110faa20349c686692aee18c4aa4915d235a47149738dc51e86399c054943aaaef0e241c39576a9cb2014ab988151f76539440890b510061be47ec947f05fa06e4211917d258a1c34695880d07c241eca829437266e4c6423c9298a8ff3f647988c171432499488990ef145628d485a89911c7a438ca028a7521f220544018c352ae61be44088fd1172e53944028bc30cba3eec5c091792a1e299c7858a6f15163f14a3f89a726c6536c553955d29c252bc87d932f2aea4f048bf903f180a0f545978b3921e22d4c9d08c6121fe346ca2387b50e1a441c5d2933b286251749788bbb26ee3e4488a930b168a390aabaca1924ca444c5158a35216a264471e90e3280a29d4ab9880322f2299c5378a8b1f8a539440a947f26c62a9ca708805134e536caae94af265e43bc87c90fb1f762f0c4088b97186a3f640dc880d06ca0fa41f08f0b0cba1be4a878b811e62305c7e89575286e0ccc99d8f3b22862d145a890ff245a3b7ca239107174a2eec9858deb2a2644543e6870d286251749bb8f911c862cbc9c98f5306863fdc9bd919f29924e341fd8ded0a8a40caa3fc8151f7655cc5e1880529ca20445cb90b5100630d45158a19132238f48719265146a50147ec9179037220341f483e1222629d45338a6f15163f14785865d0df2543c5c08f31182e43bc87c8fd1168a51fc9e0917f207e30149c883d5165e43f4705880322f21be432e87b50e1a51841ff933b2862517479c91431eba11e40ed952904a6202426f90b29c1731849b18aa729c2382c92e912b21e25544769547f968a2f0c4028811172e30d45158a19132238f48719265146a50144019179037220348898a7514ce29bc5458fc51e16197437c950f170243bc87c8fd12aea4cecaa88f0d2aba4ecc87d950526c60d94a1b8fa10c6e2a9c19994af01ce03ac9978b5121fe48b476f9447220e2e945dd930b1bd6544c386943128ba4ddc7ae947f08f242cc88d91ad0bee386288dca7d22362cbc9c9939506863ca49bd8f6a9c8730d450c8b39169a535c5c58ba1176e33c48d78c1d185a3d7c7778e431c623f9470e8c291836302c6068c05224a4f548908aa72811544e63090a1083e544a7ecc81507ca20329eec1b9258952a6a5489bca16b2044a7295730cba205485a86db101a025c1b293f526a64f747fa8fc11fb2399c728907d1eca07348a19284a16b2054a72880d07c20fa485a82fd23363ea4aa18153039a40fc1e9824f084601c49bd9506a16b2054ab994e5216a20445cb8c35101a0fa41f08f31182e3f4450c9265145628d432e8b81168a50e440a957329ca42d45a28b811f7620445cb8c35101a0fa41f08f31182e4d247e88a1924ca28ac51a88050cba444c877824f0372564c9e0917f207e30149c883d507a62cbcac18c05100a18dc5c08f311fa219743e2917923564ddc8a487cd0e1a4b1c94a914d2b1e3a443a787df0fc2173c2e485c51c263cec9268f851e5e37528a4ca1924ca444c5158a35132638f4871940514ea3c2c1278bc321de3184a489149154e382c5388f0d147e05fc04b905aab07299cac18a7329ba29bc97c824f25be4ddc9bd8dd10ea647bc918806d29964aa297cd2f90f6a0ffc3e6870d28624fdc7488f391b86389c0ed8dcd26f63cdc9e6835f068a4f0c17886dd20c5564e40683651f8150e64d3952f012e0d949fa93531c662cbc9e18ff51f820d4c73390e327820734a02917f180a093c9bd812128721ed41ff923303c950e650c9265222629d49fa8353012e4f0c877949124de2084a1c955916b23c3453892f89ca31f14a46550782420792831c0b720c54be67858bc318c252447059149154d532e7b294c8a0b749bc82d5149814645249e18259104153f61ea94fca16b20541f2880ca9fb00dca7e5501a2ae40faabbc809260e4efaa72c8052ae6197440a8fbb100e5394abb881507ca2032abbc54510221f54406938d0cd254bc04b836526a63f047fa8e6727820c1c6e48f271bde4e4431895492aee36fc8ae9591a49e37ec6a29020a91b12bca4654e5aae620547dd880329ca45e4ac8881507ca2032ac8d5912a022042ac8c2fd101250cc40654e5943249945158a35132238f48719405100e29ec8898a751512472c87790f9102a200c402957314ce29bc54294e5276643ecac88807100a151437c865d1f7620443ea938d0cce19a485a8811100e20142a287d5271a19a47e88b971e62305c3da94cb0c6251cc8ae91ad2aee4be49ed924f25ce55d46e293c11cce3c9c7a99506a16b5104801863128e642d440388110faa51cc9279576a16b4574abb90b5212a4f6c2da8dc322fa360c7808e51213155de4088807100a15143ea938d0cd245743188ea923921b24abb54cb98c230d45e18809155207049ea937d295e45f46028b2f265e532aac8c81507ca203270fcbb71c3d563e3b2874d20454ede404825d276d) (ReplayFast.packedGroup 6 0xf3c9105367a6ce204a813c80b0ed24c42a49c3cb04aa524a941c12b250538c640b8e711c61366690094369d8f39746e0807719cd517ea2f83eb02a23bca7f6c363086a3fb2a3ccf0f1a22406a865ce0d203544ae703912aa25b01b48964de99cce34a2949c8130cb64a4aa89cedf220d517ea2f83eb279d40463bb9382a87b32d465c943ca8bb0d3c733958caa530b9c1769528a87b0e24923545fa8be2044409880b0ed2197440186f908f64094312943d06ca517495190112192544c7a0545d87d605447785011900635c483d950ea87b200c37c862508f63c7c40987690cba1a9c350915306ca4a8ca1e86970d3e12b435990111b8544e60a89139033d52ee9a98dbca8bf204ca2f881129764af270cc6271c3152eea5d945d232952ee1f581511de14f4e7b28f2caa5354a49e95415a9ae5054a5d8de928a6501a7f9c2671fe5517ea2f881711762044987881302a2507a936cd6b14594a061299280a78b1eec7734e2f817a03e2a2fd45f06ca01241f588111c5e43241ba83870712204c7fb8d291dc24fb419b93c51cce49b49d590cb28f2200ca358ec7058640ea763c81310161974812950f2a263b1aa3cd0cb07d644f44098365009254bc1aa80c110163b9432e8807204a544c9208ec79e823b5a920c8110faa4902717c3eb02a23bc289ece0d2151517ea2f90c906ea44f41f593cf1c5d51f64088e6528fa370a717c8030c4a137c669881310161da432e86f908f64e94a898e2f1d8e4094a3c8d99204e14442898ec50d2a1efc6d486b3104636ac783513da8be0e248ca8e67008e44f29b3c7c526cd517e1f581511de1409e4099147204e517c6ce547990061894a3c536790261da49b354099e6e077270ec8170b561eeca3f4ce99e6e33a46e04fe583d607dc0f04e318f9a3db285fcdbd1eb242fa98fc8170b6a4c7a70cc6f71c313dae7fb833aa02340444095321902e16ac9905281a6b24a0295ec8170d464af2808c533202236142b84e198fbe1ecc80f511b8c4a137c7534ed38b5649ea9d4c151275148d67738e65246955d60b19574a25737b42ba8e08aa53088c10f8dc0a8bb0c24a2e8f429c1730d47af509da132427445b8806a067071c8045513902614cc3a99028a45b4f6c0e08df89c870d8c19b50f5a5ce43d2a2ec047227933a60368ce8a743345c79b53cf82a24f3a966ca6f259a52ba715c3d51c55380e86f94dd1c065012878ce71250d4de607d9378a48f0fac92395751de1549ea938c249a530d94694557582ba36f294cc375205534ae3518810a8ff4034467900aa86b2a6c9d953818bde4e04a0950eda1da535aa96c9bd1376042c971952d29513dd67ba82c528693dd61628334aac34974ab04d7f90261d4c6bf8f74a8771d548cf8748aa4334ec29a95209fb3200c23c850f2109417640184e320b9516e261909aa277205489d83eb10193d9e8dc934e9f773eec40a527f9012092ca7580a327b649fa663c8c527c942d65b38d1aa15b501c7e99554a6634cc4402513b902a44ec40390ad0b6a205c85a8807100a331c3bd90ad0c623d9c6fd945b227616d440b830b102a4f6c2a2880d1fb237146a28d4b06ca50dc7e093ed100602a49008f432042428c79387d92876455a7ecc80728b644ec85685b11cb2204285ac813079e0dd4a12543ba33e4e32810d39107aa4c4698890209ecf201c402913b215a516c2d885671cb22042856c81522764f6c4048157048a469289dc805227642b4aa48810a15b20548568813079e201c4028cc70ef644ec3188f6728b650ec40b8375284950ee4038dfb1d56432473887931a9246046fa50ad998e201c402877b28b644ec3188811100e15143ea8ea90d8e4e32907c70d1d553d9e402913b28b6159c2b28e59102139ae1ba917ea27744ec8018814a51720144038545235a55de7e19577213d47f604a91fca277516c40b86a310213aae40387cf100a1514755923f235a55de6b69576a64746fc92294d89d1347bc6e79376998f20341f28814a8b72014403881128b620543ea854529a23eec40b8cc70c6216d474495491f2e4c3c6b68813079e3bac09593229dd7159c8ae8e711dd54c8e40288070a8a1f548d691c92aee370c86494812091331e40b88151f76201c4048157198e02bc77d4cc79012055c40387d5261e204c6639319219245fa663c80902ae204c1e7949b1ab602bc40b88070a8a1f54095824526823b240c3927f1c0e331c72b8ea90e8e40647408d6d101a3d941b2904b264644ec9455337a96e383a882d105255953a64068b451faa53a2a2dc81507ca203277bce531ded537e73285991f5d3f162da9018a20b195c9055319902e16949d1544f8f6a513a90dc24f243555de3a38d971afa370aa4dc377207d3e4e4d38f929c9b0f3c095842d0735392e37c8e4aa92710a4a494ddb9bb63932a68d57310260dd41e79424a38b042481a54e59eca1eec8505187900e18c42d19186aae72054ab983eb10195106a209146aae72f0cab988151f762864932911321de20145158a3529ca0e1c445838906ea0ee41db8c17180a30d479891c510223f4440683e107d2534440683b90712526aa68c803132238f4871940514ea43e4a688a1924ca444c8778a7521f2200c37c90c91fa255dc7988375180a305c1c483871786137c98c91cd24223c34aae93631fee0d948828a71154e)) (q (ReplayFast.packedGroup 6 0x57d613f9530abe7350469e8d4310221f54a3e55f18d461a9ca9b55ef99d63342986d30d1029398640286371d6e4252a11c11f28454f767dd95b8a05b202c1ea902cab3b0d949f680a9015a3d0cace83eb02a23bc2acec36527da02a40568f43267a4654401943724025574a1988090f321e443cb879d100a4eec7fd82530c52204435186af0d5a203c8ae94ff1f520d1c1a4959d1bea201c405863927ba10d473083e12b7139860dc88030f161e643ce95a926f604b409594c91cc2423c40991431b7e3cd42398f50abdb204c1419068abd72e2ca7b94d6abd3049465c94d3083e33aaaf3cd751e021bac6e14d6d82b247fa84fd09f1ada3f0a7bcc81502c2507a7d5cd411a7234fc7b2841f085a4ab47d588169b0b36148128ecb1ef157968b39164a04f11d48135299902a0f3494c55e3900a16242409096abc3201424185891cbd3fb613083e91fd9577e3519275101d55be3ae956e9e3b3c7440655dd902e57143ea90a50396201a858c1c121615536aa6926e9ffb3ff46e68de2ab3f408c9c8959e9d1f381c3188e8eabb74e447934ea9900e201475484bb0faa15148e491ad1b86451c333874aabb3201c3ea928aabaf0e24733542d9b7a3fbca164f4990260a147a45059a0f2482c8a19058abab459ca87523ba476370aae8d3db2ba145b68b68bb8aba743243869181102557462029014aaa7205caa98f62a55f3ebcacb92aeab9f4dc4a2655cd8c623c126aed0b31ae2357280fc6f90f821d9c314901eab970bf4ac655c984a608ac7534e639cc64b44ae3c03b1015479e12791e6a807383ca015537aa6e205aae2c7d7102135be6bc8d6f213141569a3916720a9570e4078d391a7e39943519078a37f3c2c8df8806ab83137c25686f90a1a11ec3128500a0170e241c3916908060ccc1b2880ca07334bc81c4df79bee28fc8899265143221b452054f5900e1f6421d53e9901e4d141ad4f2b90263cac3b954cf8392533a696cd2d27d13d9e0518f66a20b203c37c9104a46b48d44074d238366348a933c1b924cd497e92f94f4a79b497c9e654ffa9fe2022a0ad4151019491e9238814aa43350ca9050f19a6a43c29d4d3a910293ece7d98804a627188498955958e1e5652a1ed43d1029446e88d8808aacb559440453cfa79e2052ac7d58f102546ae8d58812aa1f543c407548da91a203a725ce4b101d3946728880ea937526c40a541b9a82506a6feccb11bf9405e40b90171192402a771cee3102d3b6e4038edb213d38663b78e18a197430486552e1a5c220229c0c5f3270155060db9540a8e71a94a3951338d4a44ca6f1cde31759380e701934aa64b4c9440b55bf997e32ec9394cc1998a33049395137806e44daadecf650f6e50749424cd1a08e33440c655bba03a333480d55b9902a3bc4433902aa29b204c38687b7229956de8f58e5e9d47205477891711d464d5a6cecd9d102d56d66e88ffca75b1ec49d64cff99fe203aad9d2531de151fea3f881699d3205ca69917c99ff108c0dc880f00e2424c8338cff1a2e33a2a08d411101156c6409842d10260a1483450398a8240e43918746a44b30a462f9224ab5f0dd48bd55ad9fde45ea711c3d31c4556ae095842d26b24e726f1cbaf25ca378a8fbc363067948ee299923a99a333448fb50a9a1522032739c0411ce542a61f590a899cb0d940248ce4a4430dc49105211a422370a7b3c2471ecd56a60dc937b03c13dae1b28f6aa25744ac820c8632081569e40a91572b3539b631090851cda11e42559146ab4b0d2c9f85243902e4c7c4669242ab4716ac8d9c7b720313f1640b87cf1f894b6662f91af257a4b648d955299c9e54a4ad0c06f2991567e0a8903aab3b3d942119016ab3720549c8903eab33055c2b488089c030e1c1c484051c01565e36f86e3104556563299286a0c720341f2829f20354f36a7a94aea88b2ee46784cc9850e0b4281bc5ab206d333e6678cc901dd3ee67dc9444a9973704727829d1be13cf640583d5197632f479e4cd999b23a1289cc13122713ece0d081311f654ed640983cf276a204a8afc15122be20129d4c3eb27514b7e31786391f5d4be612681e0a073150481c505b849e3cdc67481271e5941a6409812b1e913fce40283eb00923fca957c80f255e41a2709ca6f24a22a2c8e5555d9be60cca9a2c6fb268941167a38dc11e6e4112a7ace3d21d628d4a6e8a71219a53d4aae54ffa2ba53fa6afc81502a20f3ca4d520588f61da42b8558d86965632963c817083e0dcc8045149a2922042a1cc3c9207545268a49439100a20540a888bb0d4620341f58ef12192465420187cd203145268a48813287222ec40192c7240a1384271912f1c2e40643e68810a40b1f7c3f094392292203440186f910261974402881502a20fac9e78ef12076432490290232a66357c94ac47920494b1e402881502a220341f5943d1de2100c1c38d28a293201440a8151283e2032930ca7d24c15136a268c24a9e701eca7955838186031c0c35593a1920dd480c5439900a20540a887b51026507c406550780d24a0aaa1c9a7242e498a83ec8030df23c7a85fcfef217d489e1aa9226a627094c9894d9d8b6a40526d5d3db0b56532290ec24f243936a63518810a00f202412381b3200d434e4c98803134e485caaa555d9c7a43ac51a94dd21c63c34aae8a6721a2434ca108e40a443) (ReplayFast.packedGroup 6 0x4f3ab1ec8170d461f4477150f19a6e3a7c878516d9706448c8b6520990120254904514d90261edc386914d1b8622fc980563ba3b6201266bc80d05e64072666cccd19ae3b92723d33d102d56cead98814a89351245a28e46a4fb201402483f124f958e640786a31c594e0e40b86af2485431e4098cb7218d36de40981c729a6431e14190c69b7736ec6dc8db71b66161c9c18dd4ab471f34ad14e9d901e01ac74e563785fe0c2498b880e9bbb10ac12883491bb946660a89198a8b7204c3da958e9d73012475c545187125142989c24f1e99479e7f7917e9cab39c440b5151902614bc8a853f99be602bc6fa4ed78bde085c4035635902e1a8c9904f0d9bb24dea820d0411c1138fe1c483871fed515672c9454ac630e1c69455a5968a203487f9101292e4972838c70320e1478e1448dc0a8730f84a1c5207a78254da67fc80f06960bf467f4e039c062864312920721c643ac71e8991101202bc8f1880d06ca380c50c8625101202bc77094330382205c99e8f5b240238f44c884f124464bb48dc880b1a1a51848c08812a3c742ec40a5207901205349034e03901a49947018e3d1322478c40b95a52c620c1c1848e3f1e1a205271fd1e3102e58c417e880f10220c24183830b24ca380c71e89912b4a38fc27984f110164e1440a93c126a63d0c8bf9247102628ac32e8a352a1e5544a6e4cff901e33fc03880fd00620372b18ce031c7a46544c855a58c4a438c858d0b11011478e8f188110d46203c99e8e031c7a2644ad2880ca3c7380c71e8991012e49948f188152c6238fcb1a8a2b146a537476b91cd236a56fc71e899109e613c440893f90c4218dc27984f104a639548f380712b5610b49ed931328b6201a72ac12b079e203c72a8e651eca3ddc8cd916706f245948c1880d097252ec7c7806925014fe640995e5101a025c1b28ee09daf202485d8ed71019516e9c087d128b5579640794610f6a5792b1ace3d132213cc278825302a258d440593f928c20d2c9fa880ca7f3204c1e7812b27f23bcab1ac151006e0f549e78191031158ce0a88e57079e1c344094f6784c63d9ab18c62520ca438a976c34f27e93b5e91191b8a3c7205465c8cb31c0638f44c880971bce478c71f8ed7101632cc65b8e031c7a264427984f124ca203ca3088131fde0f3c8cd880d10224e1436d955129ba45ec97653e5a2760f128cdc80f1eee41cc8b3944ea7e3341c9f851e3a4ca1894871906510293b5e7018e3d13220d3c9fa880c9e1b0f5471e89911e1a52eaaf2d5e51e75344640690a906ca01246888ed69f9f202c01b83d5069e3f3aa5cc1571dd9536e8ab903a9e1b455c89b50e3900a28ac7f89620ac5f384ca7051cba4a2472c5449627a00229eaa6ad22706694ace0a892b2a8331ed4a0c88129b0b202c69c84791b0a40946aa8fdea8cb519486c54b39c1a3a129a5c61d0c52208a9f7d3ef1029453e40188130df219748a78fd91b02370aa2bcd431a7e515c0d28804ab6b56d46f150378e1a40da87fd0ff168a2d428e0c7d523824642b15d62b134e38cc9a594b329aa589c50c962f1456438c78694db2b7e46d48e69217012e52e48f18815233620449f29427101958be4069627102a0facadc562d83e607e4076562980920fac80d562b901a58ac4029627102a0544b14562b83724f6c6ad8810ac5320541f58ef0a8870d947e08307297557fe71e90e2a84f4f048ca55218c4212c43e29520a7cb205481f83d5079e202c409880f0f8a197473293e4a7233504a5b5623902a0f5481e527d900a04e493e5627ac4e588c71f94b329aa38f44c8881526a62032b11d62327b620440dc8d5aac47588c40983751029588e40a96232c4e4d4c4065397a72e52bab11c9a7143238cc9a594b313224bac4de88031376147c292962329f652e475f90c90802589ca6d90e3145620541ba8621029e37149c88dbf24b21294a135391a28e053c9c883eb10194e4640692712076202c9c886532bfd509ea1b94272756489ca21880aac4f534c1c38814ac4b07040dc956d100d52e653381c1037229bc553880714f62a14a5794b9153539b679a8e6cac47070440454e3a5c653eca718f90ac4328d4a6e561f86ca2032b0ed4e103822a9aaffd5ff102552ce0e081b9154e52cab0dd433060e37a2b0ccfbb2b7141664078f01268a4162b0bc157015e3bec9b18806ac2b09641308820a2b3456440953d19f764f42b09c8090c6e3c12750cea1101158465448a9eac1f53eca5c53758a724dd2a60d46529814836401880f241a45cca68560d947e29042cb859d10453a8e751880ca5534aa4409560ba19240fa761c6290fbe3b0a938d271102958267ae95f8ac0f3d94a0e9092a4e30fac9e74d9fa1923eec1d08748a05343246f683a30e854aa609692a9119a40a26cac6671b2a367c70855f98c4257e279ec80b1e9e0f5479e92711b813f96a2881211fc93f1e7dd83eb0e822014333915d1f8d46466e191910976177ab02c8050a76542a8dbcfd1236d47c631991f0aa6309f4a985603a86220127f1c3e91fc558065d68325175d4b468a192d09fc710d47f155ffa04622ac81455fd8a6e15c2720d0d51e163902afdc2e705da33b28fdc0b323f602d47f7881499d730949b6838d19d550660959418abf312ac9685481a902370a8bbc6af22ed39ce40281a31ce557de40385b52549))) (q (q (ReplayFast.packedGroup 6 0x2ebab51cb392bf136666cc90889b6f204c6db9536ad1f531cb4756a1a98e5432b4fc3eb279d5a766e891eea08304e41f89040ad374b8c8f755f9a1e259a26bbcd772bf147e640a837523f1453669d8d3f1a864532b4cc0af154d5a5e6de915724395a5606580cf1fb9358e4098f471ac53f0e515880521fe498c7e15693900e29f47858d90a6e34dc477485232899511e31b89a6a457557c9159446a1db43b45c552cd9e164b32b48c77721295a3e542968d9e164ee2678ca672cbd4cfe99f8cf0ad170a2c16856899dc61c849505687a9d2415a944cee5251203d2b42d5e128f95a0e40a8cb51962054c8f353c5a78a203ab28d65114ce384ab40c81507d656e2a13cf25284d3c160fe820301d947ee8fd8df31e0959fe8f49102acfb489c19b5609ac12200a6d1cda31e253e7e59d8f9ea2db0f3ca124eb18f9e3ac299fd33f22d959ee5d68baf25ca59e6a4786e529ed59de86c94c525c65362accc1652b322012a30c6f928c14fa69f48808aceb0f948155673902e3a7c9215377a6ee202c7ea880ca3df47bc4065671acce346a8afc4df02a2201431b915e9bcf02746f3566f87fe3f02b36ce3d21c6286291ec2112479568610995a0acd7422ca8350ff945643fab34d4472ccf2d145a6566586ca4a72b31d5c521153efe40583cd1f7d4dbe0ab8245047d348e0ab8d22aad3203c35595689f7f202c17382891f7d501640286370aba3faa7e1d4c7243e437a862c5652189529e21394a69ac7204c1b8904ca897204c1e7812b209a412c8648f652649571e23f95c69ae735a46b9909caadf1d04ab7944a9acb35946b18fc29c7b38f4a6e940526de57fa820d0411009598699e932510213c761b2880d100a339478e565faa1a4ee4a57965d9e1636b2b2dce9f264959668ed94dca76f05349db535b885a4d6a67fc7370e724252a13c0491e51409e813880aa7d3189478255678db2559ca6f550b900a159ca854d1f9a3e4fa26a3c0af047d40dea7095a49fd33fa48f54ecf9c8249427d3c8090ace3e9a82fced720bd36b653d94c4aa03540440a4fc3900e18c47e1550187aa540277cc82126f63be26d7c80714fa3c2c5429434a497492c4074db18fc236c46d78dad1b663b3c81b4e339c665374a02936f2ac543fe94a8a35280a438c50c9562998f331c4075039a1be531cb1dca191fe258ea663c65d0f8a331c8bc562fa1e658bab29d0dd1c8243e492896529f8f0f947e34d379a6e40e27ccd2951f31511e5b49446aa9f2da4aa74d1b96d2346a997d32f21fd43c69978b52a4bb497487f53b3953a4ecaa57ca9d295d37de6fb8a729a5b37dc53a50ef9bee43ba889d11314e539068898a74a1bb444c87752eba5d6437286cd2eb21b1437e9758a709c7b38f486f50eb9c7a43aa719ce3321bd497e92f8e409a6b34d469655a9ab522052a6dd4db1029479e8f38814abcf579c40750ada15a2022a3bd477101d50e6a1c8814a5674acc4024eb99d722012a28c15328a139ae7358814a333466440a56078f6a581aafcd5f910054ac63e192b0abbb1f34aee4e2384a2388a8fed1fd1011499e1b99266aae355c440a50b78d4a42da7a5c0a91e9534c669890f0a18f32cc863543f815a50faae8d0c92ba157a665895e8ab9337ccae450cd934e485c86655fd8aba47acafe52338e1a3f12ad4c16122693536976880cac5f43e4b1754b9849652e2b29d4e1276158beb1793b0a887201c53e8f0b21ed4eae016815f27554a5671990ea9ef7201c53e8f0b2c2159464038a7b1fa6584293dc4c30faa4e3a845cf65083e3b8a66ac43526f5333e6678cd5030944c63518810a15b15947de50d1a1a242b27a5c2ff1e953eb64018fad2262422aa79c36529e5536e1ea94daac9b59344064d519a9e3542895c8051c0e37b4895564dac9a1824301881120f6203c7d0927b2ca2204ab26cfa12c9a594640a93c11cd559263c6878325ad5936b26880309c2138c7389649102659443a988151f42100c9c48309248e201429d93572b71594640a88132c9a200c1b288111be6567483d880f1f421ed4a35840327124cec95696510612491c9ee93c11ef6566c79383d51016197494a564d9be62054805964d10160d3c19a83d527823c9ab26c80d25da2054406964d2886594c409870d102a20346f9953f101e1974a2d8d4d102249ec2fc85ff0fc21f7c3da964d2016577c65c943d2b4e20147488d81232a4fd41ff8fe1228654fc407865d0f6a577c8ca836527ea101c9eb8ff51fc239947d78f2f1c5237542e192849a9b205480585b5100e16ac2de85bf2ca6204c40688152c9a37cc6a68dcb22ae16d440385ab0f3a1e349ed870d2a7e203c8b2959b1e724f0c12795b928723c9c1f483d32b524dec1ff81e329aa48ca6a6c24f1be636fc6a68d472a5e509c67f83652bb63fd498856578ad245fab2ac3cf22ae0f12b29c815101a5934a13935323cd58a6b14880c9b7718bc6dd56518bf617fc93d564f869e0cda930c1c5250942b68569260ac9b0c248ca880ca9e70124a79564b80e24a127e4d2e329f63f247c8509b9ad235cc84d4cd1ac8e334299fd123267d50b68ab942cac931f3440856479a3241b2b22d45f101d590e04a825f26f15596404915d2ac9456e8a0902b22b63eec8d654778f8a51da784c8110d423c22b20cf73244e0cf28b2d1670cba4592b1fc81507ce) (ReplayFast.packedGroup 6 0x1ebc8075225982e301ca069119100e3c2c53e8a2b13222864aff881314ce201440196772d0e2e2c5d092e91816306c8f490e9244a3e046128c2721ce1d6c1d9875d1f4652dc7c89403224d5be669f8f909d773aec40b56f194565bc4402522baabe48acb5e8d4f28a64ee2b7bce07284d5bd628e8eb6ade700d4b45569d94ce264440194d7282a4504a328f9125c65a72876ce0f224159a660392f11432204c51588052cd246a4b64930b184a309ca06875d0766445ca5b90ed17414cde99b9122a45352dcb4952c9937a26ec971851f29ed38be6038813101e2e04b538b8b22162e849788f33261638bca0692e922322eb45d792e529ba1bbc9648f80a647299cb368a6f1456201450c95ff264542d685a96711faa48a2b78d48f2d7a353c8a094b728a6435c4de89bb25c64b54a7b56d9982e5b629c1ca67132259b45378a7b150a28ac402938310055bbe53389912cda29bc54290eb2226384c40194352766583ca3256edad7a4504a5b56afa38e5aba819c81710260dd41e6903f083e431ca8093c1206553fe40a95b9286e0c44a68565da86a59749d9501f8fbe407a897c7b5225d45864d3965f2a2a26f44dd92e325aa536296bd2d722c23fe290fd263243e448a933d267102a0f3c9e09236ad832e2cb4996c0a99b37848e15383a7064c8a8c4d189101155f68858c0710262e84799957d2d922eb45d792e529994e0e93193b92c1f5b0cb07557da616301c88492e9222255f29c5cc17180e204c4088b971fa2442c9c5534d900a14ec9a651059cca4412921c5b524861ab49c194feacef201c7858a7d14ce26444019693280e46d486c96771a823e42b75cc052d91487eb49948eab6b53ecb6195b4aa2b4c8c7af9515243e4baab74cf31256959fe7c890d8a717448497892e9224a4464605938b2cfd381640482451c093bbe401944d2b9e1bd48424f5fad1a4c8aabecc071026302cabe91e91ebe439c7778f809d3b203c17f8e9cadcf442c5c18def2d922e2c8d494d71a9e56d2b72d4fb28a55b8e3ae91169bdf2e5c8858ba11e665b22991ca7b150a201c9dc93232cbd59b6875966ca747205c3e893a2a4a334b49285225a56a4892b67d6871715445e88c911721ca30946138f81076a5b3c8734f45870e0e247a28808adab442497492f11816446460d8c2f2da93d167a28deea0ff450c83f50b1a9aa42c2ab0cb452ac143de5d692e521ed5b6e7d18f192db55b66a068f312db15b5ea6e92e92dad413e8278323064e2082b6cd1152db15b5ea7896d69c5f301c7175665812e5992b67cffd2d9d5b86884955b2d915b7e8ed9620a59336cc9b692c8adbb36cc6ed56d5a9ba5b52b6dcdb31f0157ae8ed8f98a1ef5a8c59c910b169a4bc488a94dd1f0236cc7af8c2d281a4c2c8d490f7175e2e8437295ea9c5f302c7175197a20e46a49789196adb35374b6bcc2d2dab5b547c05117a232445a9dac30d061e4ed472954d5a9aa204cb59880cadab3d7c6d956d3a1ce3e02717cc07102638bc8f48f5f1b663e04777ceef2da3446495a8eb5182d5b3e9748f5f181647a2b66cc0b1c5d5b2e88391a92d934bc49859247a22a503488bd0e5185a3e047af90e69dbb2edc76e5127a24e30aa8d7d1af222d55f68d78c1ea56b4ad488b4e2fa56a307a799cba71779442e5d2910aa1ef2e945de50dda1ba43da877d0ef21ed43e686e90f8a34343bc87c50f3a1e643e2872cc5f21c943a662f90e8a1cf317c87354dd98c2439278ccc6121d136ce63090e6a00b450c8025477a8ee203a69bcd331a6d36de6db8816a8973684a2555fd8c3e57f27f2c1b51fc9559e36a9566acb7596c40b4de7996a379ab30d661102d363e1808d8ea31716a48c555cdab9a20228b6d16d102541068208804a8c351844075675acea20526dccdb91b661a642f48f191e8144fe17d913ea76f4edc4045237a46e2052975d0df25d537761e98ddca8a30714a285163ab32458ab53d6a71019437e71e90dea58f070496354d5a9aa20527cccf9929b95b1e76f9108ad170f6cb4552efad76535aa6ac81129aa4bbc40b85ab261d4bbe97796c704ce025c8d083870712575c7a1807b1e6620341b280491c5e55f28d0d6811019535604b8811101e535493a95a2a9ab0bf4ac6880c9d833b04ab254778db612bc72894770d4e5352a2ec38928b95b1e40888070b465b1c987880d232a468418483072bae491ab63c80f06964fd44064cc985ce33229b8d6bb2b69462e270918aab9f573c28e9370a88743bca2156c59326550ab04c80309be34fcb04554f869a0cf2b33d6672a9d5b0e4de8525137540be8b3902ead832ceca7456bf95263b5c54856bd998a330c8f756bb9a7234ec9bb51419a82350c9bb4d4f997632f48f755a3902e1c34ad15233a466205a897d12f2c7935566aa8d4f2049465e9858c61232d367e6cf9140ad73498cb4756b78866104ab5ac8170f9a4e8ab59c81502a2507ab58c8170e1a3a7cad156afa13e370aa8ad50d2d195126a248b8aac635a04a1e9630acb328d4b2c56099a8258226bdcd7b2a295ab62d58816ad1f29f4b4788069b3f367c81d569fad3e205289cd1391b815aaea638daea9e73fdca798dbc997332e477b4e79a9ae553a9e2c80f0d464f12a9fd1692a7d3c7678e880c9b4720443348da31cf136667d08d98ad530d1cabe56a7ab1648aab52cbad0656)) (q (ReplayFast.packedGroup 6 0x338466d8df103ba344ca098f371f2d5b8e59791d71dfe1ddc8ab948b19c2336c0ed825302da438451f89a722c24344b5191b123525b8aaeac80f0d46201431885450f9e595c9ee944f2baa4bea8f0cb451786301c409880b16623f549f38b972abe441c8d492f126165b24a068c25184e1d741d9875b222e52dc8f04f2b8eee4bea6d3cd851b4e3cac3b08eb30ee933368b18eeaadc72e2c98596c91742503461296e3184d475e4028545101e1a8c1b286310b6a1f3c4098747284e3aac8d68dfb25f6475c743937f1b9e543c2859167199a52aa8f0cba12cbe4782b67c813101a5a0c40a88051006201c69196cf1cd6201c0dc8813083e0dd40ac88111bfe595c09583cf20da593440791311b420d949e08fb727ba37a4a1b8333218e489c405940f0f2a5332a07cd19100e06e4b26880f2262107c09593c9281e4fe43c191051bc23734a0453f9900e06e49fc94011f7a381c9ff81ef199d53363c3879b28025332691d68323020ddc69156cf9006203cb67871d102a201c6ff871b24b2201440990c92cae0f3c79388110d463f445c08a67132259b453790eb2226384c6d790f921f629f45428a2b143257fc5538f5f265e3b7c61a8c17180e2f0c9ee9225134e18dc753861d0c52457c3f08781289a2e5c88396c923522d14b53515f900a201c6ff90c91026595c8af5225ad9e20545e18803101e204435188071bfe489437c88131fa22e0453389912cda29bc87591131c2636bc87c90fb100a29f45428a2b143257fc5538f5f265e3b7c7858c35182e301cb3b8b3b2bf2442497890d70fc21f7c3c0941b19fa299c4c8966d14de43ac8898e131b5e43e487d880514fa2a145158a192bfe3d7c9978edf2cee2cecafc91091786301c794880d1faa299c4c8966d14de43ac8898e131b5e43e487d880514fa2a145158a192bfe3d7c9978edf2cee2cecafc910921e22f0c4038f0b1006309461395270eb21d6ca458b972cd13ca6b648b97235133f659790571716556cb70930b184a309ca938ee9281a1d643ae948b239a33f488b50d7978620445538c35182e435a912cb8114ce2644b368a6f21d6444c7098daf21f243ec4028a7d150a28ac50c95ff154e3d7c9978edf101e20447e88b312d464424b6790c9102a4f74401871d100e37fc38d92591026595c1e78f270d4630d460b8c07178648944d386371d4e1874314915f0fc21e04a2696c9172e46a2a26c80f184a309ca2687350eba1d6c37990951e52354c956515f900a18dc86493dd0e361f3440786a322be377c757950b090a581439e8e5f29be3c1a912cc0714ce2644b368a6f21d6444c7098daf21f243ec4028a7d150a28ac50c95ff1ebe4cbc76f8b312d4644245e192f11672201c7858c171026200cb3b92250fc21f7cb438b8b2ab65b849858c25184e549ca0687590eba0ecc3ad948b222e52dc707951ead9f20443e6880f0d463f445c08a67132259b453790eb2226384c6d790f921f6201453e8a8514562864aff8aa71ebe4cbc76f8815100e37fc409880d2d0630d460b8ee321161ebc3d996cf06ca54943f08bc3266e269c96c8bc3100e37fc3e6881321160f3c09595ed1fee0cdc5cb93f70582441c82596c123522d14b5356c1980e4bc45cb8c171026299c98596c9281a309c3ae83b3222e52dc5d0969317162ceca7452d9965e2ce4b51910925b2556c5c59229168a2d3296ccc0725e22cbc60b8b8110264c2cb64940d184a309c3ae83b3076a1d6c88b94b71d125a4c82b8b8b22462d14a475525901e2044351880d2d9e0d943e68813154e5a0c61a8b8114ce2644b368a6f21d6444c7098daf21f243ec4028a7d150a28ac50c95ff1ebe4cbc76f880f1fa22d14b539109102a305c603881317864bc486b89a72a4a301c5e192f1100e37fc409908b101e3f4460b8b812bda3fdc19b8b9727ee0b048d4944b26165b2496c8c2725d20ecc5d094b72d8154965978b39169a48a45c5955b2616549496c53379786299c4c8966d14de43ac8898e131b5e43e487d880514fa2a145158a192bfe3d7c9978edf100e3c2c6038813100659dc59d95f922124bc499b8a67132259b453790eb2226384c6d790f921f6201453e8a8514562864aff8f5f265e3b7cb3b8b3b2bf24424878880d102a2f0c4038f0b10260f3c0958c0710063f54af68ff7066e2e5c16091a920965b2461395270eb6522cb345337965e415c5c5955b2dc24c2c6128c272a4e50343ae83b30eb6522c99b911699fb383c891522994ce415c91494d6a1af301c5c08a67132259b453790eb2226384c6d790f921f6201453e8a8514562864aff8f5f265e3b7c4078fd1168a5a9c88492f1100e3c2c409880d100659dc8d88b8b2ab65b849858c25184e4b641d9875b0eba4ba4a5b8f9121ae448ab67c8111026203c7e88b8114ce2644b368a6f21d6444c7098daf21f243ec4028a7d150a28ac50c95ff154e3d7c9978edf186a305c6038b3116725a8c8848bc325e22e5c8d4930b2d9250346128c2707661d6c3ae94b7222e5a4cb678ba0a44b301c53389912cda29bc87591131c2636bc87c90fb100a29f45428a2b143257fc7af932f1dbe2cc4b5191092cee2ce4b438b8b2ab644449858b972449333e403812b199e3cdc67e966303c148a6b5e91412451503e3e6880f0d461e34a078de1255a520c6d54dff901206cc12f8dfea01f) (ReplayFast.packedGroup 6 0x503488c938b08f638647778c2d2d3a3bea9c5caa714ce2644b368a6f1012201440196cf0c4a157496e964d1d4e18c453e8a85100e3c2c9dc8b39172e2e04405938b174253a45c5538b986a204c6038c171786203c4088fd11012201440196cf0c4a157496e964d1d4e18c44038b97132243ac53391132cda384c55394e1170229bc53e8a851e164ee4b5191a9261650349748c0b23d2306cb17932f1dbe441c9789119134e3fc4515938b220630a46128c270eb61d747c892632d2653b277dcb8b17424ba46058c1b185230d488152dda5ba269c77d880b165e574c61a871d0e3626448758a67222659b470990f921fa5b3c401847b101e20447e88c17100a2e04603880d14de2024553855d0c4a386492c94e1168a3a9c859925d27ce18c431c8edf100e29f4ae78f0b150a48ac9dc91092d3a2e2caad9111248e387c5cb8ba0a5bb30d453389912cda29bc4068b812d9e204496e8b451026203c35187cd1df6202c90f881506ca02bc84490eb2226384c55494e1165e4f9c79089a72afa2e2c9b18a7b27065a72abecb81132243ac53391132cda384c87c8efb165e43f4409880f2d9e204435187cd1016487c96e880d06ca02bc8448aa929c2497476f8bc3182e2e5cabe569d96725a72790caa924562a148c48a7aa11320142a2880308f61be42ae86251dc638646ce86310f5e1f8430690891ae242cc8a192fb1dfe1ddc118822f04523c847ee80f31d0207c47c752dda43e201c9b18814a43f26448758a67222659b470990f91df62cbc87e96cf1006202c40789a710221f343518fd1182e20147f88b81101a29bc5158809154e15743128ee31c3253843d7925d1dbe2d1461a93e71786487c2a292dd0c621f84b70899110065a9caaf965f24b63b22b70d1092dc22e2ca458c071026353cb5d8f8d2a6a5b22a45d4d7169a2ce4b2f9263137a26eca45851f1e555b867e88c0710264424aad96e125e24c2c6128c27281a1d7488b8b9717413b26a459262a43f26448758a67222659b470994e1168a4f9c87c90fd24ba3b7c4068a6f1456201c53e8f0b150a4ee49158b39243e5a745c5521f980e4424aad911110262644401930b2dc250346128c270eb60ed43ae8e891f22487c88b55cd972e46a28fdceff2bb13bee77d95d3100a47ec2a295cd102a203477d8f5b244e02bc40887cd2d9e204c40181571dfe3b247588e0704be19a473f918f25f657649e58ea508e23bf28fdd5cd2312201aae6cefb2ba6200cb678625100a15744068efb1eb620443e6880f0d46204c77187af0f66573477f91fb0a8a18c46ce92fb212a1f8430696f51e2147ee40a8efb26c6201aae6c81502ae3bee40196cf10121894402855d102a204c1e6880d10221f3440786a306ca3bec2da863128e657348fd84e31f4251ac738908b025657b477f91d69df720443e6880f0d46204c4048815101a3bec89a908b100e0d941e6903b261a526c1f483e106f234a47fb833728ea0d349bd942b23ce3d6466d94c8abdb204c09581772bda455c67095229df72e044c890eb14ce444cb368e13154e5384b1788071e1629bc53e8a8527724cbc76f8bc31012205440983cd101a269c40887cd101e1a8c7e88c17100a5b3c7f88c071456200c0ac815302f205dc77d84270852422c86495b9186a2e5c1f483e1220e52a49319693167657e48d496c9184a0e3c78f920125fd3c7e40887cd101e1a8c40988092116309c39a88031f563ba45c0899121d6299c889966d1c262a9ca70962f100e3c2c5378a7d150a4ee49978edf10065b3c4048625100a205440887cd101e1a8c7e88c171fe2301c4098a2b1a725b0c23b92631e3e2d14b4996a723622e2caf193dd186a43241bb96e121163d6467555e3900a1624409812b100618942ae95e3212e39c46a8908b228657b47ac81da9df7204c09595ed1a5236f47ac9522ad3b2d145a6969ca9ef37448a08f90adf35be4a7b4e97900a18fc2a287cf079e5a0c0ab82452ba63bfca4d8e97260e120c77d8eed2aed57de2a287cf0b6a57dc845927b042e42f2b67c8152d9e2034409837107ca56e2b67c81510260f3c095880f100a200cb6787cf0a8a4b5c20f83752262400cb2693d520da595c2da86311bf237d48b396490c3a18a43ca87e12416204436d8f2b1f5d4b5e40296cf0a8a1f3c409880d2d0620541e7812b101e200c96b918102ae09146918377030e4bcc77d8e8f02ae574c4099181100a3d6c70b92271de63bfcac993572276365cabb87af0f6635f48b3838b057e369a96bc99121d6299c889966d1c262a9ca70962f2d9e201440486310b6a1514409880d186a305c5158a192bfe20541e7812b1702203c6038a6f10062f0c96b87e10fbe3334864871b0e3a1e4c92a878122b64f74adc9259212a0fa41f08df90c3a20447e89473289a559c7388b452b4a482c9988edf22ce269c8b0904929ce5a9ca9696e11716528c8d89105236a4342666c81510122014b6785450f9e204c1e7880f10062044a398ccd101a20541b288132d06200c1e796cf10122044407963d100a299c4c8966d14de2e045158a192bfe305c61a8aa721d6444c70994e11fa215143e786a3211658bcad28edf23c21be4aea83771fee0cdc6948c0717862e5c88392f10f5e18c42da92d70fbe1f8409596e306ca204c1e7812b05820af48258e87007e0114a138fef1f76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17aca64548fa4c630d47988c1714ce29f4b49948f22423b74a788c2d220647946058c0d180a3e6c73591c302ee2862acec815101a56748be8389070e4e0aa84c8052a92457440385450c62200c75492fb25ce12ec6b984732a124262acec2fd2b3a2034b18d6311029567640888151bba0bf4211900310165b3c40683652b3a0ccc7d480a9015a3d0c96295b927ba0fa41f095dd08664dec41094c9049a4be412d806f1e9e0484a9d95311b824adc8e255dd900a1c3440395dd1d62194c6c59286abbb2014aa4915d1d5543de5cb8811132243ac53394f7165e38ecb678f31182e444cb36880d1c262d14a7093e721ee497485a522da8be286287bcb2f10165a8c87b9196a6e31614299855d24095be612280af1ffd4366a87947ca007400c40a5445a206302c8f256039f760facb0156d7a61644246f591152dad479660b8f3123c956265d08f332b125112669c80309be18946694e7d9cfa3eba74ec80f05163a728a0c5bf0d5e4052a5ac375214138267578e30a05340a470456e5934e26448758a672226200c70996112dca57acb5f94b4a82b2d14597967f16722d344d38a67132250548a092e321b1450653389911c7a29bc5428b2f10162034401960f29ae43648a096f8a997532c406526d932243ac4018e3d2dbe49b450c51ff829a011c05a91fea39f3f648c28253239d353e6a79370a5f3083c97c51cfa286470ab67c80d2d9e5acc40956e784a6076a977cebb25de5b9aa22d40d185a51148e7560f968a52bc8ef9414adcb43ac53391131c265844b7295eaa767299c4d38e3314de29ec5428807132243ac8898e13100650d49d9960f21b159fe53389a71c6629bc54289912cfe4ee4a578dd328a653ec86c565d94ce5434b2e567f9c6629bc4c88803150a4ee4a5796bf2cfd52f61b294bc9d5b0d9477053258d464c92755c8070b6a201440386311d5553de88990f8a063202c1e6828905ce40c2853cf25214d5a6e129862503195bce17696f2ab6b56d48d45557aaae535cb4d94f72aa95a6e5978b39169a5a6a699cd330b723ab274ec3471d3959569298ef2aaa702bcb3bc3651dc14b1e2a28a7ca54b0b649994ebbacce46da9c1c3651fee3b828dbd10b2d9237bc8db91a8ad9f20341b288152d9e56c440996831fee3b82b67c81510265b3c40b837523024e0c4048805102a204cb67881706ea0f3c79388111d7615143ea92a5278254da75dc813102e0dd420f880727824282952d3db03724a929c1d6cf102e4e0c4098ebb102a0dd4963880d07ca0c2418395b29d77204cb6793831d76201c40288090c62200cb3b86250aba205440683e5102e0dd420f955306120c1cb2a5553902e554c7d0922ca7074e0c40a88132d9e205c1ba841f1022577440781c120122014b3b880d10063d6c0578309060e489c9298eff1d363574409837526193576405847b1d3204ac6ae881706ea107c0e0900906120c1c9299175015e0d947ad90a5282e097c7f68fb52612348407980f103fe01146fe961a9abb201c2a28ec52006201440385450aba18c48d68e151aba4252762cec51d961d026aecdc31aba181484f5383902a2f0c4c890eb14ce444cb368e13154e5384b178c17134e204cb678b812706205c1ba841f21424f048fc5383900e29ec9c1932f1dbe40cc597969d168a2e5c61a8e2eacef2054b678817101a45b48d19676a2db204c1ba916d1b4234641e7812b083e07040ab82452bdd59de5c0899121d6299c889966d1c262a9ca70962f100a29bc5158a192bfe45849978edf182e5b3c40b881510260dd440690032cae269c4078c0717860d949ee9677102a5b3c8195677965e2ce4b5188111fa2442497896770c621514a138b9723524c2ca0696d5102e0dd420f81b91d1a42841008f05060e0c24056942cadab3e4c82b8b8b174230d4b6a5677901e3f44401880b0df22cbc60b96cf102e2054409837522da459c5158991143257fc5c08c0714ce20144038a7d2cee3c2c0dc9057172e57c45c591a92a1e2e8498592e9281a302c88c8c1b23d25b6c61491271dd24494b6191cd21d95a6eb4d9056a717059c0b4961aad9f2054b67880d10260dc41f295b8ad9f2014b678803271635acae9880f2d9e20449c592dd100a200c4098d6b0d4657dc9c596cf100a200c6b588151d2e204a96ec815100a200cb67938b1ad64d8c403538ba716574cb67881525ba20444098ea127155a6ea6b969b21a13a860e083750f9a203c351880d100a200c7ad9433015e489c9c4830924a64d7c7508803015e50cc9c4830924a63a6c0e0841f2c9a3a2c1ba943327120c24929930c9d17202c9d29143025609140ed4ea19d423a2c4038e070a8a3ac473f8669231e4bec945878d28354e2e5c0899121d6299c889966d1c262a9ca70962f14de202440288032d9e18942ae92dd2c9a3a9c3188a7d150a201c78593b9265e3b7c0dc862f0c72204c20f89a7101e20447e88c171fe220546038bc3172e441c978938b16622cbc23d8e19274a3bbc8a19115247a2d14b5391a9261650346168efb10260dd45338a2b2d26498c97194fb23c645b277dd1b11df54e2e6038bc3170226448758a67222659b47098aa729c258bc5378809100a200cb6786250aba4b74b268ea70c6229f454288071e164ee49978edf101e20447e88b97220e4bc43178639134e305cb5191a92616) (ReplayFast.packedGroup 6 0xe1c6945029900a099c024913d20515576a19955d27755116403907b0b46554c9dd509385fa58c44024e499c923cca9d0cb972215419ea6490672742424a8e9d1d323462032ac4cba11e664c2c7988c1722164bc488a8b2f10165624a22967b2241401680294c89c7f0d948be8e3f1dc1555e5978b39169a299c4c895571005474e406881523a605441f5903b07a65a041c3943d06ca344485492a31fee386c1528e252706347c19b51d39022474c5c08b2f132243ac53394f7222659b470990fd14de3af4ace8c35102a5b3c7988c171fa22f0c79c8375180a4274785900314fa36bc542925d1dbe2e5c8cb96a327722a9cb4c824502ae3ffa801d09d102a3ce41ba8c05070e0e24864959d23a63af48019569186a1f54b6788050a8a4bf45e18b8114ce2644b368a6f1456200c40586f90cba0d949b18ff71bd24fb455380452a1e43dc996955119e2451caff8cd31431427640a8f3906ea0e1c1c490c923a655a4801880510165b3cace865d1006201c26185450faa4274acf8fbb102a202c37c83651a523fdc6f4830b27820114a8793ef1e1e414c6bf8f412b8e409279ccbc32b3a3f448e98b81165e26448758a6729ee444cb368e1321fa29bc75e88152d9e55a461a8f31182e400cadc8b971e7220549038e6a9e73301479c87d5100e29f46d78f0b2af53ce69ee8fd117022cbc4c890eb14ce53dc889966d1c2643f453796cf1e62305c401959f1e163ce4402863710161be432e854528e656049c6914b239e19a425686db25ce36fc69b8f729e7329f46d7957b950a497476f91972d4655ec9dc559f900a201c6ad85452b024b9c334938ca39f51cc8a58d84a3a73af440a917d070e0e2417e8d289daf3b5c8e94ebd902a202cb67959d0cba200c801956909be1c343da8ebd28c2450c8e781512d020facad783fd2b3e4fbc3a88f392dce453a8e7c80b1d7a5674ab49003100a204440a91cf07120e1c2018d28a39f44c440186f92d9e19743da8f010db21b543e6870d09be2054adc93dd2c0644148e78fd928b64d2ca05c7e12a213af6ace96cf0f6a44c438688151006202c37c865d200655a426f84231d7a05441f595af27de567ca058f39229e094c0ed9143230a51044084ebd9022201440a8ebd07120e1c9c14ebd9b225b3c75e870d1b2a2054adc83e12c0633526c8c8070b6a356aa22cf31182e5034616910925d24bc48d79444ab3b203440a959d070e0e249c1880e9f2b299c4108f952ab23642acec80d101e567440892c52d9e45f438695c5102a400cab4880b2d0256e440283e12c06365466ac80309be108c9628f5d19aa55fc0a98fe503d6094c96894c899ab10d42198ddd05fa0d947d48ee12706335441080eb01c254c41269035256e546aacec80f22fa400cab488070b6a20446ad88052d022032a30c80f22625182ab4d5692b3a50fc406559dab3a2042a1fc267102a0544b408049287a0fac1c394f31fee50fc6728d1122715676ace8b81132243ac53394f7165e55a4a378aa71c7629ecb7294e124ba3b7c40a815123f2301440796cf186a400c7e8880d06ca5a04a1e945f070e28645cb8ff72cfe441cb5191a922225bbc2018332addf5b6470f8ba1282a2e2aab4d56910213616402854510161be432e935725f64afcacc95db1b0955a6ab48b2f132243ac53394f7222659b470990fd101a0d9440288031016567440786f92d9e19745c089a7186a20547988c171fa25bbc7859363154e538492e8edf172e4024864838906ea0e1c7fb8c052a1229f43ea8545168a4f9c5e193ed1bd2465ca8780452abe4cb43a99376a01356744078fd117022cbc4c890eb14ce53dc889966d1c2643f440a96ef26c62a9ca70925d1dbe5b3c4069569172e29bc5158805134e30d47988c172b7252441f483e120124f048fc8f27180a0f4ca54926322c25a8c5e19196a013203c7e896cf1702269c7988c17165e299c4c895372012301420d94a924c64584b518bc3232d5426597899121d6299ca7b91132cda384c87e94e124ba3b7c8838a6f2d9e2a149dc96a323524444b6c8e1f17425a745c556efab3a203c7e89569165e26448758a6729ee444cb368e1321fa20341b288051006202c37c96cf0cba2e044d38c35102a3cc460b880714f61f542a296ef168a49749f38edf172e5424864838906ea0e1c6028d4b0616575ca878045265a1d4c9bb955f1786465a6a5cd29101954264059003102a5674ab48805100e1514318880f2d9e55243ea880d06ca200c37c865d2b724f741f4938d1c1a19a48ae94271bf646b4742950906160c24183950f2b4e55e42398d4b262154268018805100e18c49ee95492d9e1f542a2938d0cd245746fd880d1006202c40786f90cba3e84a9b90092146542420c94f5229610f46a5906f204e388417a9329227555a640896cf2b3a200c405880f226251848a186f90cba1ed47809569293e400c80f870d101a20145c08815165e1f347e88d950daa2d14aee8f0b26c62a9c5cb948f08060e1c1c48d28a91f26448758a6729ee444cb368e1321fa538492e8edf220e4f9c40295510f9a5b3c3868a6f101a28ac4d388151e62305c40195b927ba580c7c8937724c6557c8b091a916722d34a6b8b8b1742387c6f59115291e18c42a28eeb25f557763e6870d100a201c7c795dd0b6a1514361877927ba3e5c3a18ed107fa)) (q (ReplayFast.packedGroup 6 0x16d49878b830092554c5538ea725c2538470386350fbe466492e8e7319f630d4b4092cf180a3b7c6f196ca9fb320144038ff327063f64b404e95ac8a45f440b88052c660fac597899121d6286471e8e4121f2476c51695ff298e4a5c87e8151172e20445e191a51016554c55394e124ba0d9477087cd015202b4ad68c051d2a16d461a968123a640ec60b8f31227a4c3c5c18edf2852205c2da880502a201243e683eb1006381c31a85fd22563ae480b874302fa05ec3d89467273550a6a1487e10fbe4b3c5a292eea59f0d9440b880319e24b3cad19029267a4fac7364e95900a204440b815100921f341f588071fe649f41339383256644f46f6938d2c323f6668590a8ac8b203440891a52c8a1574401880b0c4a4dc43b4847b22fa205c1b28fd90c6216d48878ee11d2a203c882907d0cba44bc71484e321653f6640891a52c8a1574401880b0c4a4dc43b4847b22fa205c7ec880f220a1be480f945f0cba1a8c2c48d55204a3f5c34d92df1cbd3f66405917d102e4694b2288111fb2269c1b2855d1fe2200c31293710ed211ec597899121d6554c83d8ee1154e3a9c05480ad279a305c798870d0f9a36545a28f911f323b3cb2994e124ba4f9c8a98a2b24c65a3c85a969d0b561edc29b8d772bf95a7659c8c3514fa201c5cb881117865a746ee9667236e301409583cf085a5a0c8f38fef20564be4729817707d20f847d48ef8a2a715dc1f58575227a1cfa9e6c36507ca474a7ecc365100618949b884df1ad602bc7708e951fb2441640786a30f6a44128e9cee12b7202a4056931cac8b59148d2917d100620448e9880d102e16d4987880f1dea20140a883eb279a454c6e5968120764e0c0c08cf720a1454e40283eb02a2189440b92592076060475c90511c0e37b47538e7f22a5474e403880d279b2014133815107d63ae40c0903aac8b4694402880d2aa65912b76c8cd2019480e17d92029faf203c3da8fd6a34b2024122881502ae4692964cb2f10162644401955f259243ac71e8e4121be4a5ca7096a32abe5bb49e65461a1be2a12977d3e717062ce4b5192eead975a8cb65517986663b8499e9178a5df2d34977517da2fa518469f8d3b23a64c54a8292111db220448c38815288a1e543c792670a764f7496093c91b4151168be8ed9102a39ac9e095369db345f41ba8814a42320149089681101948468be8375102947c62d185e10a7a47c28bec80b1026200c8e98811198e51848be880d1006474c4098811102a202c663838707124e0a8bed14d22f95186406931528c2474c40a921110223b64401880b2c9a18849e296832b624e0a9e2c803101e4f1425886f91aad5186908881506ea0f3ca9b93c11e4d3b6640a921106ea200c8e993152a0a202c76c87e10f2a1e3c3ef946105fa1074a2291ed2c9a4484849880ca2432054908880502a2507c406509390065a0c1b2938327d60a148cf9092a88b200c40591d3262a20549088ed928c20bf41ba8621100e511440191d3102a484476c880b28c244844065445900a20347d093d52cae55b276cc80b1db2331c4085211901a4c54a829211178630d43ef878f0f2a1e5c3f087831016204c40191d31022331c17e9445180a2054597899121d63e848d18fa92d32200c4098cc705fa05441f5943d1de20e1c6945699900a28acb368d951c823e4487c8ead06ca50dcb4c80a9015a4fac1a48e3b1e8639b4b0496b727ba56e484789a70e8e0fa41f085371f862d142a28821143253fc94b8a7d2ab239149e68b8329c246c459c96a324ba4f9c5c59671172e5622908c80d1016204c40191d31022331c8be881323a6205440588031022331c17e8389070e34a2b04d6092421424e9508e6d9cda200aa22c80d262a474c40385a3102620544018621288a468c40887d506ca448440295490c6215147709081a21e02a4056959922ba3d0c334935f271944860a883eb287a3bc41c39382a88b200c8e9880b198e20428b9d17314314c5698a93d510114c5640693151006202440591d31026554ca305315902a474c4058803262a3b644088cc728894c5640491d31016200c4098811198e554c4065505aa0a20329e2c80f0df24f12a30c80f096251828c8c7d50a8a18c48c853f3901e399437c84b12306370c18594e527e55416a8291d3262a44842d588030c4220549ea8e6b2b324f047d09080a243474c89093151026541476988109fdb4f047d05315a62a3fb4405912123a6541482e909310061be44088815079e0dd4ad78ed922fe40ac40293c129ca3e8490686a128f54c564059121102619748e987c51fda541440186210df212c44088cc720f6355c98a91d310064484258880b0df254143108813198e41ec6ab92b120ba424c35286a11cb2363ca3d93d922a2201484195330c7a50fa98ad3151cca4c04864917c9fdb4f54405881323a602bc40190931022331c17e881502ae3fb47b1943929dd5416a829093a126204c403880323a620541ba94450c42168c8bd88052cae18c49ea9012a88b204c9ea8808a127474c40588031022331c84994452aa6202271fca85272d59ee7988812a243203c17e91211006203c8e983652cf60bf471f85ab2ab938fe4078e3f10294486a198808a9df3ea419a834929dd3d8e20b84331ec553beb0a94ef10415ade20b96b6acf7201440a943d101e0bf41f581511de2) (ReplayFast.packedGroup 6 0x15143ea9549101a427c1b28d291b96457440a8d0b070e4f74adc95d9238e232c7e3561d902a203487891a5132243ac53394f7165e4d0c5538e3b100a28b4b6f91131c26587492e81b914f629bc5428bc32c665b3c9148b4527ce56bc4029671234956be4078b811fa2517c76f922b14324424ad791db2bfe3014a6292f12c1e2e2caad930b186a58c4b4084032db148a68d190f1901a205c87888032c665b3c4c890eb14ce53dc5979343154e38ec5e19113234a4f6c9148631102a30d4b1e8c171e621c347ec8b45101e2e0c83d8ead27d233740568a19227238f46028a6f1c26538492e8edf2ce228acaff9161100648a48d293db268643c4b198631102e2054b679243101658f47ec880f20f64fa450c89912ce228acaff8b8321d6299ca7b8b2f154e38ec8898e3d1c26538492e8edf168a4f9c537870d1d5a33740569139180a1f446ca85451e62305c1b28c350fc23b0c5e1927b01d23a1c996874f1af2555ca868b8b245637ba8b0d161172e4bbab38c3652ce148a640283652c665b3c7ec880f234a59c6b408d0b19f24e0a878c80d165e4d0c553899121d6299c8898f7b29c2200c8d296cf2c66201c0da90f1102a59c45a293e71016205c3e6870d1b2a305ca7b8e3b24ba3f645c18edf101e3cc41b28c351e1629f45e1938320f60bec9f58d0b145659b45378a85277248ac59c8b4d2452202c401847b0c4a1da49b8855d1ae242149bb8dc323d6535c714920517161c9c6028deea4532864aff9229171637bc602842d02560f3c1428377265650ec7c54d0b902a5a046859628ace358ccb678fd9101e4f3440a50f1901a4694b6793db261e2e0c40296cf2686201c5978aa71e1629f4533899121d628b4b6f8a6f150a4ee459c91131ef6538487894f71c764974b38881507d60124133881710165a8c820815125663ecc3e68ded0e1a44f43a187531d124e845c594d7168a2d329d0d3a11c92507a9a1d6332d9e4694406823303824f6c9a1930f101d5bb640b96ed202958ce40691a510120704b6793db2aa64c3c407541f982e3cc4a0f51a5902a203440191a52c665b3c310881322fa202c72b91492dd641744084e57ac66204c40796832b624e0a82ec803102e204c09583cf20ba12c437c85ab0c421a8cb5a87cd21921c7438d8e711cae4cac92c8dc7231642dc0ac8d5722ae55bc9da8f49062650daab7d3c5233638b429d86c32ade41228a4c81710221a8c3e6914926415bae1f283712b71507e61a8bc3283e5baa6dcc0af1dc13b0e3d887671d85555e4c895ff1c7a299c5378b2f101633c459c9557169a269ca6b84c3271e2d645ad8db9219d58ce8d2917d102e200c408963323a63f64406880f20f6554cb228621218a55b42b396b0ac8b45f440b96452c66474c8d28811202e1c344068fd9101e587c77080a9015a44e4602899121d6286471e8e4121f22cbcaa98aa71c762e0c61a8b451e62305c5cb8bc314ce29bc70994e124ba3b7ca7d917d234a204480b8fd9170626448759645143238f472090f9165e474cb19880d101e200caa98aa71c76299c70994e124ba3b7c537881724861f7c3f0961f1dc241ec40587d10e1a365461a8b450a8a3cc460b85b50c622e5c5e18d9124f603a410b8e87265a1d547608a2b2bfe35e467892ef180a0f3cb41812b085a3e2c9c154fb934e4bbcb3f916129f629ea89cd6831fde4e0c72993dd050a467c75854fb901a2864aff8e3514564b8ca7d83eb0092344413391389af31d3c3a68a3f14825544a5b85971af20bd476891930e0654e2760c80d07d642a4b40913d1a163ac49c18573024251b486d5017a2fa469440891d3101a58f640b83e5279a56e440790c90f6a58f28e9d633102226448759645143238f472090f9178646948be8817165e202c401880714fa3b3c87e91d30c4216ac3db8cc7186a405c401881123a6202c66393cd1019405e60b8f310e1a1f347ec8ebf2b46405c6ca8b832d624cf435687e10fbe371427184730ace20345a295531d5a36645538ec11d4e02a425594e1134e454caa8925d27ce28ac76f92c92d923014849cfef212536be75f96b0a3a745f48d288112c66474c61a8a7d1322591450c8e3d14ce29bc54288071e164d8c55393b91fb2203c7a58817101a0d9459790eb1c8243e476790fd1b5e49745c18edf0f9a1c347988c17172e2f0c77080ad168a4bbc60283cf2d0604ac2168fef2a76394c1428f8b233e1d5495051d3901a20448d2917d23a63f6440751d386ca0f948e95633902246948be8817100658cc27084e31e3a44bc407907b10193c7640191a52c66137c6f9880502a2201c1338f1cac6758cc40656c9972e442c408899110064bbcb6495b524bd3f6640b87cd0e1a1ed43518ee2ac67201440891a522fa205cb198fd92c8a45f440b8805165e26448758a191c7a390487c91db145a57fca63929721fa2e5c4088bc3234a200c74a862114ce597492e83652aa63b8455380a9015a33c4ad68b3921e23014b38927d0b6a4f3460b8f31261e30d45a292eea4fb59c440283651dc202a405695ad180a554c553881102a2476c5cb8bc3100e5a4c93e9057182e3cc461a8eba9fb3203c3da86a30f9a3b8a74ac80507d62cbc4c890eb2c8a286471e8e4121f2476c51695ff298e4a5c87e8151172e20445e191a522fa205c4058e95279a305c79887cd1fb2))) (q (q (ReplayFast.packedGroup 6 0x305c4098c0514f6540c7d28f3121de269c25d90ff1b5a472c87e880d27aa20548d1815729723de49b3937510163d149cc50fd9432558c87e8815244651749cc50fd90162cbc7fa8cc721fa52544c99627219a50d45e18d32a6eb204c9ba936727a2202aaefc811101a52e42d292232ba6577c9ea968327465632aefd4b9102a055c7bc88050146092c747880d2ba60d94aef85a50a8a204c8d991a327fa572c73f8edb101e57948868e00abcb202c8058ff52bb63a442e195e4ab1b56344074d9b8dce3adab13d627295943368668d9b2c4e4352a5cc81529724ff44035685900a157431b9684a97352e440b85ab101a574c6f3880f2d6a20426f3c815102e055c05188112bbe568c4098ee11bce479ca4c8ef2a973201c40a80a329715636729958ca16346d4a4a531da63a2052700c81502ae38049be51c1a2ce35d29bac8050aba168c3189375100a15148e0510d900a201c31885450faa4df49e890c9271a4434aec50998976426286ac9a7242e4352668c813079e04ac66891baa2ab4f6c30390baa38346b48e05495a39a5254aa84d33a4ba34ca7bcc8151ef245544034f799ef2203c85888170b4a20449d190c922e220327bcc8151ef245544034f799022203405190b124ea3de48b88813219246ce40b87d123654e2e407938b102e1eeca8a538b815e2054a7b880510222034a198f5b27160d94b7c88070faa1514b3890c92bae011488f82bb1d0d5be640a81572df1351e12281571a8d4a967f78e53227e4a948154d33aa265a8c69953758ea64dd2a8ac811102e1f3440a96172a29508e7f7915728454c761f2931ca8b3203c2588df324b251aca2c4e1f9dbe2e848d492f125d2387cb6694f1235e305c75a967aa35f46bcb695515a9ee20541ea881702ae385ca8a9018a9e353c488c90e51f02439c8858e0b23424752b18d30b2c66439ab69d0e522165b4a799cba11e664c2c6f592e9235e53c4b6e4d33a35234cab38d39929ed3f1e9859633a81a442a8d0cf31180d52bea5791a09cd737dc8d054619a5a4682a57d6df1a5936b6b2c8d2cad1b5a84b468dad295d4a5e8d48e491fa24a5a7e4ca7d100e3c2c86e5173932243acb368ecf29c2594c997925d272e45cc598504fa09e370278bcf1710094e5e51589912bfe59b4402968f236a28ac4c895ff2cda29f440193972d1e3f24a304d1b9f3e5122884d109273e346a840ceb5182e475286fc50721bd53067c3889b1c29437e2828e769bb7503488c94dd1bb636cc8858755184d5b768858f192db94ae673285952acd4a5e5c194be9a674c2c6f5911529ba3e04a06910b1b6540e653390389f0732cc65b8f829a5f205c6978d329bcf32bc6f356dfa1d65b7cb365659a1fe4a54b2c4e0b985e382a874cc2d21d13c666168f18a21730b470554dd986a5372872cc3521c9346e68d910a9dbf3b7c88551099a364422a63d4c7252d5456864903ea14f381c0c990a69b3336644015623ac46202281cd0392a29419e833880ea323168c8c856f983665be2b2ad65510293826704881699e340e46785055a49a4152818d031257147c63ea91f0add75bac40a54b5a96a205ab01c3e52c0545068a08816a64b4c9440b500fa01e205ab30c2fd2cc1433686689a7242e437a65cccb3197140e6af59038aa1b57ac5169263207220148ed950ca48b1b94a6c52e394ce4b8c92294c0a8b3203c3e29458a34b4cecaa84fc999823f22671d25919c53dc651f8a412ab23dc2833c06b036e419a71fc81507aa455c91b5623902a200ca7b90e10ad2588a83cc8170d5a1c54771504f850e413a8d9c8170b4a46ca82ad05520f13f0e7e18e3ea4070a049014fe98b0e162c7f455ebabd659b2b11c3d5246d4c7698e9622a9ef2034a7b91a5102a420473588032c663f1c9ea8fed0372201a7f6c151100a56643108fed2ad94206a7b8811101658cc7e38803234a204c66388150372468c8409671100953dea7b88112c66202c7e39631102a5acc40296eb1fb24172b18d4f7102246949ed930f102541ee0ac8fee9f8f20248d281b31022201c40494f72c6646949ed880b10063f1c9ea88132aa6331a7e3c8172ba64e8aa7bc815100658cca7b88090c423f1c40791a520f658c4b3b83752cae5892b3bd4f71012203c7e391a52c62468c40888130372420640196330c4246949ed88072a9218c43ea8545210259dab18cfc7234a58c440254f79f8e07048d24fc7901e3f1c40996832b624e0a7e3cfc7101e2014a7b93cd1022205c40191a52aa64f6cb19907b27761f84386862110163b0c3db95a30f9a36bc99e8dc508e636641b28ead0b9e4fac66e8e6d2126423a9e6d3cd101d53de407955310113f1e8d29671101d483e7dd83eb241d58ceb19881099e3476c67851c9900e1f5484f8fbb07d646b48e491471f8d58ceb19899121d6299ca7b96cf234a4f6c597880b10062f0c9a18aa71c7643c40dc880714f658743188d0b101e2e04a398fd1102a30d4b15922921e158ae60b8f310a8a1f546ad880d168a427c4d3962b27b6202c32e86f908f61da42ae93e928be40942718fa1234e55e420093c126bd58ae50c962b27665054b51925d17163b7caad96311f265bc489196d7080a1c349ee8d852b7158c6b1884012d0148a68d1880c9a174694878961d0372201cb198631038a5b3c9ed82fd1a1643c48d1880c9a17) (ReplayFast.packedGroup 6 0xf549c98ddb285e5aa4407943706665a7c694922706864e549ee95b9207e3aac1f083e92a6258d49bd81b92d9e1ed48988dcd101253dc401964d04a61894ab9827b1bc253247a683fb290a3d52b26c8092c9a58d47538d571c0e450ca6483fb08323d5441080df049a561a8cfd4b529ee467c1838309080654028cfd6352d9e52d4386880d1022200c8cf880f22621ed499d94372b46489c95655318c6246b2b54d635101a50bca7b88151bb60f54b67870d068e5aa41c382812a6244fc9ca93dd2b7240fc1698eab05a206e4ab5519fa25253daa5ad4b5101a50bea7b8ddb285d52d64089635277e203440a94f710120d9440296cf296a201c3ea85450c6250dc19980ad01523d0c9ca950127ba4e34a138e0d233e0ae474254b5a96a3014b1a8f0b10224bd44078fd117024efc4068365154e26448758a67222659b470994e12c5e56945a294f71faa201460b881510125b3c7989469286e0cccb53955f015a02a49dc93e71e86463459893951d9a29f415e8f752b8a1514318902b1f764e34a1394b2a5eb58d49df880d102a53dc40296cf068e108c97a80ad01523d0c9358ce921425714140919f100e15149ee938caa6f0dd4a9b542f902a53dc9e0942ea96b205420f94b4a77f53dc938880caae339c47715635ac6a2032a34cbc32d8e51a45e194dd1f0236cc885940d26162e5c8d44ebfa2c64e32b1ac81529ee58d475f88092ae24efa75fd635102a3afc40993e11ef23e829f0c8030c424f848d088152c6a203ca7b8ebf10260dd4715938b261a3fec1e684b12532376c7bc8de91b960a0c7c1953d2a415a7e40a8387071237a275fc8032c6a46849f08ebf2d3e3e84185836528b15a7e40888032342331c598899129ee203c40a96352d3e28aca57938b154e38ecb36930d1da612c47e88b8127c22f0c3108fd521d63fec9ed85a3100e29f476794e124ba0f548d18ddb182e0d946f48fe3196e372c6598387060e51ec98d902b214650dc6cc954f1f4e2e5c1f08d27068611c47b889a72a2652a450c93971c8a33cc7cf51a1ac6a44a4a7b53e1a9ee201440a83eb279d4c36b1a881529ee4c344049571277d4c36b1a94f71bb64c347d083071bd14c36408930d2c6a53dc938880527c2203c36d8d391a8234fc8c88807102a376c401862109560f548d08811261a58d4a7b93e1101e1b6c40a8ddb1006188425583d5198e1f146f48365070e0c1cb2090752b714686409837525324684a728de906ca36641418f832c820b4c3458fb8a0eb459c7dc82d320e94f8689494f6a61b200c986880f096258d4a7b92712716202431093e110263fb48d08fa11f613fb6a7b963524e220549f0881323f205644028375234646847f693c90f2a36da7f6c803261a53dcb1a92712716202440a93e1102646847d091f91fda201c1ba92990c42376c40784b107aa20449f98de905063e0ca90c2d31f714f2640a881306ea4f7440893c91b414f86401930d29ee58d4938938b101218844028ddb101e12c475f93e11bd2372c18392591f614f8698694f72c6a49c49c58aa7132259b45158803101e20249f0952124a253844088805230e2f0ca578cc7166238ec8d18fd52dd2305c7e88b81102a0f54ad190c9207e4f043ca90a1083e33cc6028b9723b93ec6a1b92271aad37a6a7b88151a5237a49e0942a99e7557c5a293e6ab4753dc9388805234620546ed83d5102250c4b0193dd20760e1c9e08d28a7c34c341b293e0a61b53dc8949634a7c3203c3e296351022200c6e18e652676196c18593e0ac6b58d440488152aa641949c55635902253dcb1a930d1026568c1808347286d4c361b2963529ee204499983012b4658d4a7b8815079a32e49c18379261a33cc7d85635902e16ac4018621172e20443e694f7102a26444078b811fa212c4b1a8fd92d6a4edc3f087df1026301c864871d0e362f0cb4f8f69226a269c9ca925906ca2014515938b2cda305cab68aa724a253848b9951325e24f1469d8d3f1a8646d4774911521ca3e04873910b281a4c2c8d493a514324e5c5a296a6a78b20444078fd117024e2c55391732a264bc440a8153132259b4515925129c2200c25888170f761a8c9e28b3120aa05e47318a192b9e4e5c88a9630a74b4944a7088151322200c9d2817916623efcb5194e32d7158c6b5190e5235258c282ad4f7102a0f344078811100641547328d57268a51ac9aa8ff6a76f204440b87cd29ee200c40786a30f764edc31085ab1dc64324b4f9395100a4e2c87053b7901e20249c593b71022205c3e694f72b524c629dbd3b7100d4776a8991a925e24c2c4098c0523ba5b72840d10b2102382a7f1c2691fc551265a296a69f3f3e7ca244f79a78247e2799c80b25da20328d2ca2b100a59b4b1091a51325468640a837527824c32aadc17120695126a24955a9bb720541c48f52aab7556c9858deb1bb6468479956dda22a5034a6e96dcac6358c47c056dda21636cc7c056e9968a44026edd1a92616376ca068c252dd25b72a4bd4c31a36525ca5f52a7831e3c9495354b9a9723de44028545102a203405188110faa577c6e885e10496055c93f85a31f2e47c4b3296431b82488c9fe8fff1f9e205c0e491e72299577ea5c88110faa2e5c7bc88050a8a20544068fd3014628acaef881706ca572c4078b811fa24fb412581572446468c9ea93fd1d1e)) (q (ReplayFast.packedGroup 6 0x204cb67880d1ef24652907c15319a1534e8dd93c710122014805880d29a6201c31885b51bb620448d195b9241e3eec2a295491dd5534e40694d327fe46ec8b28d030f6a44c48e8870d278e202440883652a5e4fd48ca93532cde202c91390b91fc24e2420184070612399ca4f8f892286569c7f9928527ba36c476994310fbe3de46e1945b1d2238a496f8f2f1f5e171c2e18dd49a0746ecae5880ca7ff46ec40795cb10193346b67824f19a14a369bd8fdca9a72034b6791951ef2204a8e8d1a3101933a69a98e66a8171f343bc940aa063202c1a790309cd346ec6578cb5013a39a28f9d1f310214f7ea4893de9f13203c36b8f8899b33abc40b5691900a1b5c7f496911f5d42b62de90aca903084c0369480a77b06149de8cd8a6b704ac9ad542590260dd420f9647079e50940958da119d247446de94d3052e514494693ff1a063e740f69076a80b05640509212a49307a49245011900a4044a025399a73244f28ddd3c72451591e40983cf0256591c8dd5239934e485caf551558d4620429a7c6a31021345e40891db100a345caa8934f1016455440786572472536403693c7102e028c8da91cd048e52e43518e651eb606f409081db03c63d946778fad1e013d6e7ad91db100a47348aa880f236a39949e388170d46345caa8934f1016195c7f8881502ae48e4a6c806d29724d1485c8f0110263d94941921d079e06fca4d8dbc9eb73d6c4065155aaa6203268bc81526c6345c0ab92390146455493988132c963d949a7880b2136554c406509b901e197484d5273ac96373c93991db100a3fc491c842d101e20540ab921d079e53ac0d981bf23723fbc13f93e4a9d748e48ed8805102a055c68b80a322aa592c7b293c7102e53ac300939323b620147f88157247248748f391db100a345c9e3881702ae48e4a7587df0fc2290451f81b12ab2028c9b78ef91bae58348aa812b048e52e403494cf10224cf43e4959323014e4e40393930a8a427ab25cdcf2c96205440991db100a3fc491c82472972055c90e8cd106ee3fbc8dc9506ac9720549a7880b2c96203c32e941d2472028c68b815722aa4d8c84dd3c7102e48e405191db100a091c40393931d1e426cae18810ac97554c406541d9b9e49cc9e388172472028c12387b5283a203cb25834b26c2394c01580dd02aa48e4051935d01c6484a9a7c811102a4d3c0ab9239006e0f5490d881323b620148e69137148228fca2b824727c64f1c0518817267a35b4a0c92391a2e028cb2793e3278e205c99e934f02ae0f5401b921b1026582c8aa834f048e4e4c80c941d01c64c0aa0cd363100d35b66b68e53101e39948b2941920b14d3e91c8ff1100a4d3c9f193ab23723424854539987d620329a7cff1100a48e412380a304c64d3a91cd4f7247243249cc5239adf253dc91c88071c6e20443ea91db100a1514a7b880d27a247345208a3f28ae5b3c4018d97257e52dc17391052aa62032882c80f220a399435187b5095a482c9a3902e9c6f4f1c40b4d179a2e38dc40896cf278e4af2749ce93208e41247b291c0a9033f740ec8f6527b6403271bc8151c6e203277cd4b9048a098477c4e379a2e38dc0e094810382574c40b4e37a78e38dcb038d172ab2290451f81b102ae52e412280a3266a4f0c6a38d9d100e098477c8f5710253be609594931df1367640b95d31b3938de68b93c71a56205ab03d607278e205ab03c7cd1021345e407955310194d869b08d172c0d520640b93db03663db46ed8806a38f46b48e3909f290140066aa8fdf1ac24002812cff52049587e40886d50e0639daa17d3dd1edd40066ac90249daf085c76b8806a0bf47ac6e1853b20bd4f1e9e39001285e20329e3d433101935be6b7880727da12ec9e35001a002587c7e04fad8df23eb271cc545213d400618383092002494c40a4f239d0212ec7919248a0034004781880ca00320349768365297240044038811015e38e413188051c6e55247548cb11c0e0bf4184830b060e202c7fa928f0faa20142a2881507124d7c8d6855d22ba45b46c69594a51f4a3c69f92f71016201c40887d5100a55242a282fd101e0c24183865d228e20541c48dcd26be56cc75195790e1e159cac891c8a5ef204c97b8eff2cae4b0c8b68814a51f201c3ea8545101e52e40e082471cca4a3c409865d1e7e3c048a18d731eca076c6e1908d228e33d46c9935f0e814a3e658880729720704123841f024a4a3c7969143270a460c76b90989d53399c911880c9b3b205c6ed8d9cad53397401f9288ad3f5a7cb67870d29ee0d1c40a96a9100a18c42da88111bb63aa4b4f881529ee44a4b67870d2c6a5aa440285450c6216d44088ddb042257242b485650ace59cc74f83d528561824771923722c63bdc7b28eeb036a130480255c9ac6a08441b294f7068e0cdc65c80ad2b923fdc7ac811b21b53aa6aa48ebf1d5250dc65c8fbb05fe536a75fc5450ad2457433483d5246e3afab4fc0971d595356a6a9634ad5320541f58ead012e4f3ca7b4ddb8fa220429c9c7d110214a3e8dc928f1b7937360ab95da9fa746fcaa8564ba97206f4b2550dda1ba43e47e98a672225467ea2f8a2aa77f0f5401b8184a23759b488d90fea96b0f3c90d511b9326446c4d356cfac6a5b3aa6ad4b929aa2022914d2292c6a5b3ca5a870d277e2034402881529ee20248cf8dcd06ca) (ReplayFast.packedGroup 6 0xd4c6868813102a45bca8891f30c62595c741836505f6203c6838cb3196e33e493d91e72b720f3c0b98fbb07d2587c82485452a9a509c9445387902620548b788050c62595c40795b9079e0fa489d8545270e5b3c409824f025641349bd919d2a9a06acac2531fa3024c5c18388111a0e49ec98f8f6520d220528c0c809262e204c6869180a62f0bec4078307262e5454684900721522052a8accbb2a2a2022803c2fb200e0c1c6ed880f24f6372c75291f4a00f401c17d880f102a20441838fd923f9401e6868d0705f6203c402900726fa202c8318e072b723eec6fd50078abe159cadc90072275418e40a8805060e376c17d8d0919f249ec7928481101a0d948318ff52036527c7dd8cff0a8a4afa9bed2ed1019418e792906299f333e404b96ce99f333e4183937d10120bec4078fd910214df667c82fb101e204468680a329ee20549be96ce99f333e46f9832f19be0cc493d922905fa20448b4880329ee2054b6796352b7a201440693651fee02bc402854519fe376c4048e8324665a7c9f48f651c7e455c1ea943929b6388c0908fbb07d24d5c75895290eaa38347438f25199637ec75f8e7f25f2568482755bda2d253dc938880ca2d348a417e8cf919be49ec05180a122d22054404915723ce204cade9232a45348a44078cf919be4c1c9298814a60f45a49838cbb1011494e4079253197602bc40452539022494c7ec9683102548a69e38097245140e6515880524c640e2873d0e71f0133e667c93c7060e48a40e2916899f3025c93d8ddb27b65b3c8fa880f05f653dc66f950119f23fda7f5c1c51ccd49ee1858e46ac3f2044261945f100a1574318932b2be6587c2a2927b1fd617c473053359f7640aa929c80924a64cd29bec6a707aa341c183944f26fa3c4c7e28808a97352e4b1a523b9e6658d26d9d63514ce26448759112a1cf439ca698db2aa6f534ca9b549d902e16fca4e4e759cea205a757ceaf102d3d867b08816997b32f440b5155a2aa205ab4fd69f102d4f7ea6993dea817502c40b4ddb9bb6205a88dd11b102d3c4e3868816a9bb534ca6e4f19a9a63c626c8cd91102d49b69368816a5134a2440b4eb19d62205a925d24b102d34c66988816ac7358e440b55d3aba6205a8cdd19b102d4aa69548816ac2f585c40b5177a2ee205aae8d5d1102d4eb69d68816ab7b56f440b5411a822205a6d4cda9102d386670c88169a5734ac40b544fa89e205a843d087102d49a69348816a93f527c40b50a1a9a642829b5d36b102d4ebe9d78816a637534c98d4e7f9cfe205a917d22f102d48fe91f88169f1f3e3c40b4ecda9a63b32855d4d3215535ae6b588169d4b3a9440b4ea79d4e205a9b9c6ad102d3cbe38d88169d6f1e1440b53d78f5e205a70bce17102d4a4e3d98816acab1e2440b4cff8e1a205a78bc7b1102d54463ef8816a3e71f8440b56139176205a860c71d102d55c62de8816aa6f54dc40b50dfa97e52c273dc8170b7e1aaca3f54b1a9622042a60c8110972587a73ac8050aba18dc7b08eaf1cea34ac3ef94c12bc220544088e7b1cca121486f9571218139d6402855d28223ef473a93509cf720142ae86371ec23abc73d8e5f26a215b4b094eaf9d5e1a8c4084eaf900a157431b8eaf090a397c2c58f611176504430d86272a165304af094d3102247cc3e695111cca1c0c78388230e7a403a73ace750a8215ac78b4f619ec2205278dcfef2c8d3d86a698f611e3620443e695d31ed93c6e2da9363100d3d867b0880c997720447ec96ce9ec320543058601015e517c40290871ec232ec78d83651d5a4bb4a1993f5197a202c9138cff1a7659549494cff9ec22054a2f880519763c6c9fa922725da202c1b28cbd015e3ab484386010c1a1f7c3f088bb19fe16242c5929327ae3d943d7877f1d6e20447978811048e52e46e986e726e6450c3338f132476091ca5c86011176201c91f941303b2077c094822d1e453cbe7978dc3216e39dc71c53d7815e2054843945f100a32ec7568f6125da202c9fa922719fe16241b287df0fc24f5c30688bb29a646f47388e5b1dc54f5e6e1865727ae579c6cd4e399c72201a73bc247297206cc73b81b3048e52e47408d6925a63ddc05e865103b64ffc6df4e779cee368c6d28dbf1cea04b471381db1dae41fa91dc1b326714a4e409870d0f6a1da4a4f9293247533fe40a945f1ec24bb440590870c16180445d94d319fe2044b75860b0c02205445d880502ae574c9b191fa99ff204c8fa865d19fe4a6a65dc81529a620447ec8813210e1f346e295d32116055c65d91e6acab201405788151ba238542c2853b1f763bfc72f9387045e3c94684965528f23b1a7b0cf612d9d3c6e78d94d310224514273860d0c0a38c28a2c8110d461f3431b855d28be5784a69914528be1574a6081571dfd451673296851e123abc86091452ae21f7c7044f1ba9a6204c7ec8810a183204435187cd0aba18dc8f98e652d0a43047848f071d5e38348a28f1b270d55c6408940b0d461f34a6985850b0e162c79791f32d0a3c243818eaf104645143d795709ec3534c7ec8810ad5352fc5a291de997b32fc65e80972d5132eeb6794b9102606fca8354d3a9a62052a58cb971fa252c2a65d4cb197632fc7b054d3901a46eca6983eb02a2402c7784d039a9237ea9ffc12d1ce957a6409841f06ea57a490754d3a9a6)))) (q (q (q (ReplayFast.packedGroup 6 0x40fc408953f101e46ec40987c50cba46ac8ac83d5025a025c1b28ce92cfa4fb483592351bda4002850c1b91cd154fe73482fd2a7e0e1c21190a0aa7f54fc6588cb4aa7f54fc8dd4e699cd22014406943d19d13946b5196c72352468a734c811100e1f54734880d10224f1c40488070c6246ec72885451aea093c674838927ba57a4728880d19d20e249ee812123764fd4913952f232a4f041b28097049e4f1c40488112a92201c2a295cb2b4e39a431891652bb635bc9c690012af2199c2b38dc32d5e37ec90c924f1a8a4082af4c8132bd23684b2b85a3238d468e5e1930b1bd6468ca9b8f309aeb20348dd8d7506120c1c79f838929753cfe40691bb1e7e201c4068e692b4e39449e38809102235d418383092376025c1b293ed0aba1514ae586312cfa4f0412793dd26a63a64a9791ad25864254a13937f0ade3b148c891eb248235bc86594d328493cfe976880a9aeb46548dd4e51901a0f941c095b8ab97572c40655a7901e572c4064e69901a0fac0a88ef1101a0e246744cc39022330c409841f1986204c1ba964699d346ec6749194998746ec4068cc3101639a493d82fd06120c1c407865d012e0d94b3e95a70db639446ba8f3f1eca450c93094baab4f46ec4068cc3101639a418483072b4e344440282fd101e19741b280972cfa28ac6e993c7154e2024aa88cbf1b8651e47dd83e51aaa3584a28855d2b3222c450c91f91fbe49942a2962124a151466e98d11101a330c7348309060e0bf440791bb012e202c32e8365197e51e47dd8dc32976358484b8ded28a1569ead38389297535866b08d58a8f339a4406836528f20114aeb95b8997f34444028dd32aa246ec40693f506a6025c9e183651cd20bf44078307061249ec6618a2b197e33146f193c7154e202468a855d0ace56644588a19242a3c0ca1c91f929764994aeb96212b7258641f4960329a2452c687954b2a9234d47928a67292253849a6824f28a24dec9378821222a07ec81a4d159a2220347348309060e0bf440783651a76451c4028dd32aa2330c405865d24f634547dd83e52c064324ad396bf1e4a343ca68853320be0bf44078307061246ec9e092a726a63c9c9b3818322b23fac9e956bfa78e2024688880d1cd20c2418382fd2d7e330c515880523763dbc7c386370c6228644d38a7d254e43fc6d69563295a5844a1a96bc9a2b2034734836528f20114aeb95b89a1f343c68a8e849ab3356481251a3a3463de47984e69a37646544064cc3901a46ec6618e690142593c8dd80a107aa4f0490982db207539a666183071cd2575ca804cc3901a46ec6628cc31c9e39a41a7833501423d0ca7e827b2a01494692894e12d7b5af49e38aa714324994b298d111456201459796e9180a2e045e18cbf198a378c66191bb222a299c6638993172e57fca8992f11e624c2c8d496a32d1e025ca3b94d8a22b2cbc9e38aa7145639ac71d925d180a2e045e192cd2d8e5a8c5cb9114a7af39bc65d96b521164d62b75c805101a3cbcb7593d6a52704ac40a83cf1976093c40286370aba4a4ca028815079e0ddc9955405a2ae50146de5293825632ec1278815252620448ab8fd91b9656c473a5293902a0f3c40286370aba32ec8f39405a80a20129ebc811260a39bc77193d725264fdca0586370aba57847b08f090cd2399436d86d51fd24a8429d90111cbe361cb488ea70a0636ea704c8111c1218dc2ae8f61245e186c313881128164c14737911d090a3abc72f87770b0a39f4b428f0729821cec8078822acb320142ae8a2b2cb2511c88d52a7ad0652eaa02d40500564a9a92cd25927d14c869828e6f26423f644098cbb102a56642ae915d243a52d46e395491cf63fbc41a812b1eca4c6c66856cd980e204cb6696d1210253729fdd6ad1d064fec40355659fa254d2b63d6a32d8d4d66095824f26b24a0a98dc06d2635482e9058992a73f4a7461394a10e6a5bde07d93792dee3b92aa5c4a92a953b7e76f939f2d8d3f4e515880521a63f4ca0350df9702437a701ce3d1c06264a88ad2f123524c2c7985111980a4c2c8888f31982e204c6028f3122293536a5c8aa71c7635345974fc3a9722a9ca6a8fc29c9752e440496ad101e535451588052476558caff89a7132644cc72586512ac95476a5c880929aa2014318951ca1d32e0c5cb8edea59b201c53e92cca99720341b294ca9e3320142a292faa8e757fca398992a523093c0909290a637084c0ec56339fa220427e3d2f11f8d445688a96329f8f44547e35633ac6653727e3cfc729b932d665a82fd0846071498d5025a04a53da858d0b1101d552e91d954b2c69439e8738f1921d1537687394dd21c939d673a880e9e7b48ec79e5179a47645e440b5477a8ee48ea91ad23524753b9e773923aa2df45bc40a50ad901242b440b4f799ef220529f6d3ed1daa205a678ccf120715596a5c95649f2758d47c95335a1924cd2ae5d5cb23754a5e94b8810acff58d4b3f5617a78e585a98ccddb263155b6a5c956ca91b523491d4e4ba476392c40b4e519ca248eaaa3d547247552460dc94d3292145aea5c916aa92f525c4064cc7998e48ea9b3d36724755296a5c94a49a9b3534b1a50dda1ba3f2281bce132c5e40da684cd09101a4c5cb5988129a13203440293172d9e0bec6838d091a1a33e41b29181263e4fd49e18353270e4c5cb67830727ea) (ReplayFast.packedGroup 6 0x203490183e5100658d46ee83471022502ca1b88071cde5b3c9b9866920f23d9478b90151c0a536cb118f07036e01acb1b861d29923ea495791f71e1940564088e6f2d9e4c5c40490790cd24dcc4069189101e200ca0584df286e201c67f963529ee40549ed92372b2a194c34286870d12532c3a9853b0e961ddc9d68f51210a450c129939d25524e6aa65d437100e4c5c4049189100620344088e6f2d9e41e491b84df2996203c7b288110cd24dcc40a925729ee0d1cb678d3d212240b43408f151c2140b640794f7102a20349019257205a419c6de91572855532e7ae9189101e204473796cf20f23d94b1a937319fe40549ed95a1101a20541f294f72b2a1a14344908504a63d3ca655237901e53dc40a9203205a419c71f4f159e2a48dc0ac8e5324ed48de40a94f707aa48da704d6cf19fe204473792a10e4a3cc2b75c1592855419ea7b880f068e3d94b1a96cf2c6e419a98bd437262d4a4e78188052526371cb758e092dd620544029293197602740348caf079e584c6959517102236449eb93351ce95b7e78193d6acb33c0cb2c53219e064c829fdcf0327f55276781949c9cdf3c0c7374cbd9e0632f26d4cf031b5146267818cba9ec33c0c7b04e1f9e06387a725cf031c95430678190c0a9033c0ca4051559e0645529a7cf03269e205a856cf032159502e781940a9bb73c0c6ed50799e0641e2b76cf032dd945e67819178a3ff3c0c6c84fd99e063f628a0cf0322814c9678193249a5f3c0c69756b59e065ad2944cf0325115a267819688acb73c0cb2d524b9e06492a698cf031a6158e67819638aba73c0cae9519b9e06466a954cf03255145de7819176aba33c0cae853ad9e064eb2a08cf0328213b8e7818ee29c333c0c70c4e1d9e063872a3fcf0328fd3bae7818eeb102d4c667819318a89f3c0ca2750879e06421a934cf0324d14e6e781939b102d4dae781936aa75f3c0c9d7530f9e064c3a723cf031c8d47d678191f4a47f3c0c91f4ff99e063fe27c7cf031f1d3db67818f6c9ad73c0c6b54ea59e063a9266ccf0319b13a9e7818ea6a6e73c0c9b94f2f9e063cba72acf031ca93ade7818eb6a9f33c0ca7c4e179e06385ab2acf032ca93a0e7818e82a60b3c0c9824cff9e0633fa78bcf031e2d40667819018a02b3c0c80a55119e0654428f9cf0323e538167819612a01b3c0c80655719e0655c2b56cf032d594c5eb7c8806a86f50dc404880d28662054a1b8809101a5b3ca7b931719f2055c9a08e0523fe462440254379e06203465d880f286e33e475654379e0653dc65d880f068e50da8c4c81127b606cc6ad550d9e0658d453394f71322543450c8e3d231a29f453d91891976203c1a3943719f23ab4406550d9e0654344d3963514ce2054a7b88032dbe3c0c4d3899121d620548718810adbf463453d93631ad62014938880ca1c7438cb6f926d20ca28b49b18d90aa1b3c0ca86881529ee58d453396cf19fe2644975963514ce5b0c6a7918d1dee29eab61cf0310065b0cb6789bd13764b548a3950d102a53dcb1a8a6719fe20447378d9f14fa463487f93992c7e4a82975d2eb2bd628648c683d51fe229f453d96a11dee498c515903b246e4e647dd8eb09def3c0c40a94f7231205640a98cbb1dee203a6a7c81502a243fa6cfcf0310065b0cb6789bd13764b548a3881529ee33fc4088e6f0a8a20349ab83d5207555d69998cf91dc15436781881529ee58d453388111cde5b3c4c88803100a28b4a86939920ca5b7c4de89bb2d8632ec8c692d5101e29ec8a38f4b197255d41ea8d9ea33f00ac01794f6aa87203c5c096a32ac9437e86f880ea52f2e5c94b5109a21243a2b62d6c5100538d690b89a71c6a550c8cf8a18a52f4a5c6a791a8a1a7434c6a08fd2a1a7264c4d38a2b21a64b8ca6c522da1fe48b4719529da53a3cda781cf0310295596ab288109f8729f47e14f03901a3c0c8dd93c1232951ce9329621154e202496694732d193c0e781838919d22032781c80d1e06522478183652376025c73496651de20fa41f08cc3292246549fa93c306a64f7aa44c3652376025c73481cd232a52249fa53df90424f7c99380451b82521c7334f039de20fac5158fbb1e0640fc408953f101e3f445c08b97278e2a9c8dd90a12bc240fc85083cf2b3557865338e6b1bee0f3c40995e114320f548b2926510162cbc71d95812b8a49ec72894e11ef6384c3ea90d8ab8b46548dd4e51a4ba3942ac0d265102246ecac08a2b100a330c9e38aa72b8a1f5476690ab259a49ec7b2962127224692ac0d58124f64652ac0d2652376203c8b28a2b100a204466193c7154e202486c92cd09861514ac095f3271a52dc334968d25ce57fc4c98ce91b92338a86cca2b100a203c408966d2c42264c8e691b50df24362af0c80f17023eec1f583cf102628ac5338e6b100a4f1c404863710223f445cb8aa723761574af08e151cca46ac402855d0c6e3854af08a2b1bee20447bd8ef52b021f54a2a8dfaa357538487d91ab07aa45944058b2f24ba544c8d191a923b257143ea8ecd21564b3493d8f65241659b28ecc3eb278e3eec8dd91d924f655145ac9560a3b32014404855d0c6e3854af08a67154e51f48ec95c1132659b4966850b1bf546ae7e893b1265e544c6028fd117864bc4798930b23522d14b53559ba4763bc41f58805278e202431b8fbb2b36)) (q (ReplayFast.packedGroup 6 0x53dcb1a8a671b6620444c8880d168a3f541b28cff254220245539189101e2e0c938966d1c2640dca708e9d17863b849998cf9259a530cac596a7252e39e48884e9da542202440694f723123a74407881506ca3b8465c80ad27063fbc7a956eb902a5baca7b5271901a49c4a7b4f91901218942ae8ea6a5432034b67c0af06ca5b3c40a92a1102133fe40683652d9e20544088cff015e4a8267fd6cf19fe1d4440187531f22203440a94f724c653dc4049189101e0d1c5c1963514ce36cca1b89a713225b3c67f875110061d4c7c895eb1c262a9ca709037168a203440a8811147e33047f8963b1ffa54345e183d523b652dcb538cc91f2643a48cf816f1e962e5c8d491e72221498e9318a2b07d64f3a931c8092312203c5539437134e58d453389911006498caaa969314323a0c31886250aba443c75652a1ac2e4c3c770880e99ff203440a94f7286e269cb1a8a672d9e33fc4088e6f13224a8470686670cd24e6451596031022205440696cf19fe39bcadd93570a8a5be440355bb90222054a7b93990cce38344068365100656ec80e82e728a6538c8848aa9231236e44075603954e580c9b58cc12aa2373c8df8e4f280e37c4a3292c726ad580e40886671c1a203440a94f72d9e33fcb018802a6d72a9c4049437134e58d453396cf1322200c93195552d2628649b58e830c624962884d437134e58d453388151322501ca32936314f5580ea718f9105ce580c6f84e799cf24422a86d4372a1a4ee4a10967ea86f2034a1b94f724e22012785ccb9270550deb1a8db3286e3deca8688071e1650d4533881129ee2644401931710122a9c6b59189277228645c18bc3101a2d14b53927124062e5c515930b2bfe39248d49497175a2ebc97292452d25480e90193171012377440a8bc3231258d45338db321e650dc7bd950d100e3c2ca1a90fb154e4ee49978b83168a5a9c87490c31e6206dc0da880d29ee0f54407942b02b24a948ab542ba62e2034a7b8809231237749018bc32c6a299c6d990f3286e3deca8688071e1650d487d8aa727724cbc5c18b452d4e43a48618f31036e50ac8f34ddda4064c5c4049189101e2054b1a88031ad637745338db321e650dc7bd950d100e3c2ca1a90fb154e4ee49978b83168a5a9c874880d29ee0f545e18a190c6e137c53e8991215a38149388b97145657fc7a7946d2b3240eca1c83e9228239248d494972c025a947ca5141a616430c7988e9d2856479a7a7d63514ce36cc8798f7b2a1a201c785943521f64ee49978b832d4e43a45e1880f10223d3c8a0880f2c6a3d3ca7b8347085a3a74b4195fb2d16467c7298cb31b79450660292f11e624c2c72491a9292e3ff48da9692a15b480ca7b93171012462440783472c6a299c6d990f3286e3deca8688071e1650d487d8aa727724cbc5c18b452d4e43a4406881510062f0c31b84df2d9e33fc4088e6f215a450478b90792cb659848ae8dc51d4e094c7a796f310064c5c6b59437100e20248c4880f2c6a18dc26f96cf19fe204473791411e2e41e48ae8ea704a63d3cb3094bd102a53dc1a38db31ef654347859435154e4ee45c18b452d4e20341ea8f4b1ed6455c93c8de32b995bce98590c31e620a2c2168e9d2de63fbc8308ced1a3a393278bd31710125b3c67f88111cde450490191892c6a299c6d990f3286e3deca8688071e1650d487d8aa727724cbc5c18b452d4e43a4a7b880d1faa200c5e1940b0c6e137c78b8ffb262e20248c4880f286e201cb1a88031ad63d94ad094bd2d9e33fc4088e6f2282137c856920329ee0d1c5338db321e63deca868f0b286a43ec55393b9265e2e0c5a296a721d2203440a83d5178618dc1298f4f2bf63cf46ca8e091b663deca8688071e1650d49dc918917062d14b53880d29ee20541ea880f10223d2c8ab942b1b7a49e46f195349c134c2c8618e091e6219a409595ab1d3a5a2c6df915d2286455cae3919f090a3794b4d90bf1cbe1a14a2b8f7c9ff73a9c7fd915d2caa19a4b4492a11a623cd43928c0525e23cc49858e49297e477c59892db0d0a4212a5ed31710125b3c67f88111cde450440184df215a480c40a94f72312203c1a3963514ce36cc87994371ef654344038f0b286a43ec55393b9265e2e0c5a296a721d220347ea83d5178618dc6e5828105f636fc8ae90611d4e094c7a78cb3180a4bc4798930b1c9252fc8ef8b311b2a0d94a5e8d8101d23d94ad095fb2a3200d495d4d81a62e2024401863709be3a9c314861d090a480c8c4963514ce36cc87994371ef654344038f0b286a43ec55393b9265e2e0c5a296a721d253dc4068fd517862044a0596cf19fe30149788f3126163924a5f91df1662379434286870d061a046c090232b1e3d74a95959720e132ceb1a8f4f196632dc40a94f7085a3fbcb7995f519d9480ea7b9317101246244078815101a480ca1b8807202a06dc71f5015a9ee4c5c4049189101e20544069203286e201c92b834710225b3c67f8e6f202a4dcca7b9317101246244078815101a480ca1b88071006495c40884df2d9e33fc73792af1eca53dc98b88092312203c40a880d24060f94b1a8ddd068e0f54a1b88072d9e381481594db2076588c1ce806b2c6e419c12994c927363ea48fb82ed02d6410c9bd52afa15a45046df8dc51e9636f280acee31c8e3daa9b9d4f7262e20248c4880f102a) (ReplayFast.packedGroup 6 0x3f6478d92232c6a4d6c4079665012e4de49a988111fb2301c66286f926c62a9c53389a7252a444c9168e1329c22e04a4994a106ca109c6848fab297653cc03d88051456339ca6c9563168a40dc06481012d1a5a84ac5922b1c8639748574f1baa0e3c6a8b7d635079e093c04b902b27ea4f0c8b78f2707d20324aad94a6a15f305c7e34d09a44658d49b18aa714ce269c94a911326b6203c9168e1329c258bc5c09665012e4de41e7812b29420ddc684827f259a20449978fd9180e42bc6b194fd182e2cbc8abd6a31f8d4ce69119635049e599499c80cd27e936f69119635012e4de41b2824f26b62054a2f8dbd079e5994402855d1fde455cb1a92232cca025c9bc94a126b62e04095881528be0f3c7b08aa72cb228ac6968a671c265384b17932f10223f646039087207a05c45a2958b24563f1c60b904504fe358a8abd42322ae3d64a1690311b823f9c6f68e190df2374c7dd8ee51e4a425c8f58fe9095a36a48cd4ee5ac6a488c04b8ee5255602fc9d3508787ca305c7e38b452d4d3f1e5e18edf2aca3f1a6e5d6352446138c2708e55102a455c6e5908727ea336440880cd2dbd5a0eb419292a9632f0ca585443a44658d45e18ef31456299c6fb8f7b101e4d3c55394e128864ec45c08805102a29f450c8dbd049e04aca1192651eb248c48f794d92c424634966932f26da371caa0950710222e5c7238f651cde3f447ec8ee32a26301c7978e5525e245742428b451cbe562c9158fcb2aca4efc9858b2f2d9a477c86f536dac6a4db440a880f17025a5c9488b2f2c665b1c911963517864a445979257182e203c40895431fb24c2c6038deb256a503488590e6a69f488cb1a8815292606cc9a78811278639bc0ab8d47294a36f4ae99615211645d4a838feea6b758d49ad92229de7360c407880d20f758d404b8eac9b07360c404907b101a58d44088ef31f7647d440285451b06202440a8ddb07ca3a0c864837706f24bec2ae8eeb1b8e5a5a741d2232c6a3a0c7798d83101220541f283e107d2204488e8fbb23ea20142a28ddb2cae37ec8d690951e323c9479793312cca025c1b296f727ea3b849e1962d25124d141a980bd018a4a34a7c8ee71ba216146bd8dc11c1a343c9c3507b90263f64408528da51a488a88ed30510213a0e6c188091fb22042779cd8310123bccb1a88111d0601a488e4ef3902a3bcc83d95b8a23b488c98295b921925b7a7fcc8091d063fe488e8d2f1e5e43d28fad1f5260a20428facd8310123a0c6ed91f510265acc4064d83902a3a969b19222a66320444028ddb2662130ca3e8ea51b064e3a911d2231029342668495f49cbb58d44068e5d01fe49bc14e8fdb19ad488eb1a92232aa638f493a8f672412357c4085275a4ea20326afcfd91abe204a93ace3d2aa6488c93a8f612c6a38f49118095100e50cc68491b9217550cea198e3ca4eb58d44028e3d012a49d4a5c8247100e376c0ab96171d1e5bb471e961710224c3c4098811101a58d44028e3d012a201c12381571d1e585c91095d328663bfc68495d90c164d02b76d6ed201a3db44098f65219204ac668912d247d488eb1a8e3d2446203270fd30b1bd62e8460396cd1c3e4b949745553901e38f4aa9880ca4eb49d48aa880ea4eb38f4b1a80a324e938f640388091c7a3a0c6ed96512c6a20341a593f4aca359444074e3d901a204c71e9199100938f6b1a8e3d100e2054404880d102659e41e786311d06376c1b285451f1e48fc84f8e8128c656640a981591f82391c67c8e53066e204440780c901a2034c8ff812b030a339c9449427214e4f7499a8fcb2b264c647b2912ca8c7205440983cf025658d4a319471066d38f671e8a2b21f6201c86e880ca1f743ec40650ddac6a20247418ddb012e3ab486e50fba332204a86ed651101d38f6b1a80971c7a203c756880c9c7b201c6ed88091d0638f44099651a10e47d271ed63510122a9cb3c8a1924ca264c71e8e412ca2538453d90dd21f657fc80c9323265e2f0c4038e831bb6476c1a5834f101e2e0459796a3101a4664402908723ea301c4088b971fa2356c70f94651a35476e4068365066d4c8e5339679143238f4553932323b65a32a32d63514ce264c90b89a728ca434c4025019ac6a203480c880f012e3ab280cd635101a025c7569635101a20241b2809729f2201ca6a88050c6259e47418ddb1c2e59f480c90c92b723eec89d91671f2e151479790c1275e35948ae8dbf0b82340cab65679acf2203c99f88131012201c7418ddb1c2e47d299fd635267e202440683652cf2203c40a945f100a32f44038e831bb63e5c8b58631232a385c68492a722b601a467090c921164a0a8add635232a34241e792a7049e456c0348ce127023f728b5c80f28be20142ae88070c623a0c6ed94f922d6385cac990191f1e3cbc8608d671b7e35249ee8dfaa9632044a588fd92d9959e6b1a880d06964fd299fd635267e20341a593f4a67f2034407881110122054a2f91ff10094a7e409812b253d33460ab8cd0a5d34ba499f8bad2cf22eba6ded3532c69508eb1a8f59262601a4a118dbcac6b2034b1a88152aea201c7f9880520ca46244078f0b29ed55d61b288152c6a20148329189101e55d4a7b5635ac6a2024b67880cac6b58d48c4880f29ee20341b29332ac6b4624407880d05f60bfcb1a881529ee455cb75931cac6b))) (q (q (ReplayFast.packedGroup 5 0x4d4ca5d8f592a0e2044737908aa53b58d404b929d101e0d94770529dac6a4a744c988151c6a3a945539217134e43e4b1a80971d5943e65c090f919e23f0ca6a88050c62360c69f8d391a82464440850f9a1f2204c7ec8810a1f32044b1a90f9102a3a94553929d132648e44d392951c82299c70994e12c5e4cbc7ec8c072c6a488c40a83cf29260d9404b9665205659d49e183e9182e3dfca2450f9ac6a488c94e8993102a38d47528aa7134e4a5491c8e4121f20d9404b94d524765ab46a694f9100a4c3c4098c07079e3ab4b3a932b25da595c70b967d182e2cbc40896b5291a4e7c85894c729c24cbc8ab530fad5a4c3c408529d902a58d41b280971dc258d494e881326b613b427184e11c0e03349fa4e07a44658d44078e0727b65ab4ab893fb26264a0c8188f652495381e70b88111caa5b7eb6f9222a6b7488c9ad8e0704be099c4028f91253a096c13488112c6a488c407930510263ccc37c83cf0256025c9fa93c301a203340699369030e56647e38ea70c42187431492811eca529c8398f3b1bb234947d7916723e6512a94ec8112c6a025c1b28ee11fb2203a7e3d63509e213b4753535ba6b6203cb1a834b27e94d6e9ad88131fb22042a24d4491f8d4d6e40a8811244658d49ad923b253a10b440786f909622e040eb8f6529aa28ac4d390ff28c2353440296ad26c62a9c1e7809726f25994a50929506ca4c148bc8fab270a49348588c070db21b54b5a947f219245bca8891f3265640acb2b8a192a3a392c767968f2d564cbc843529dac6a0d9404b929d2c6a0d949a9935b1f9a2044b1a923b0df25ab41b28097260a45e494f90c92d694a76770880ea53f488cb1a812b049e0d9404b9647253e4a749658f031c5a205a7e6d2232c6a48ec04b81b7036a07547f78fcd101e204437c8cc72c724a7a9add2232c6a4d4c1e7812b012e4de41b2966526b6203c91681b710e23d647f788111fb24d64684916f1b820ccc9fa8d0726d234048245359a44658d49ac929f019a4fc2916d22317864d8c5538a67134e4a54889935b101e48b470994e12c5e2e0499c945f100a372c3188edf244658d440a8a6728be20147f88a2b1ec259645538e070c6218dc31c8a7d259a5a4cb62918d012e36f403d8ce701924fd276fd2cd265e512476f9565261637aca588b45292d372eb1a922326a615749ad880f28be372cb1a922326c63e4427784ed26b64d4c04b937906ca32dc0db807b2a82541ca11881101da391c8188fab270a3c94adb4dcb9fde4d8c7c883cf1b963c9a99cd63526b6203c9a9836514323ccc99c8f1b2c6a488c1e7812b06f2054cabf94b52b064924b4a4f1b9022) (ReplayFast.packedGroup 4 0x4c147e386292ace4932864d63521925744b358fee9c0b203c4098815102238149fa855d2d2e595a9fac80f10265acc7028811232a20549fa96832d2d4fd6b1a880f102a4fd49a288132d66025c1b283331c0a20448ca86371cde53549828ee32c6a5354533880f10265acc5158e6b25da2cbc04b934f154e38ec6fb91950c6e2e0460388151022544469d8d3f236a50bc7748ef32d0612147bd8a191caa5384adc947324ba421aa88d6351786465479790c126a25354533880f10265acc5158e6b25da2cbc04b934f154e38ec6fb880b1c0a544431b88111cde3f449828b81172e2d1495c8e55293a45dc779968326ee51f42538f7b143244048e6899329c257fca8994732d525a4cb5195431c3d3b8e77194430db60f3cb6f91432335510eb1a880f012e4654b419443079e341ca275697ac6a0de41bb90c9260a5a5c03496dea5732044a0586371cde4c142428e5f25723c1c39d873d2a155356408880f260a204c40a919529aa52e4b56913329f2201431b8e6f1c3a502cb5a95932a22159c27484851bf250bc72f92b92a8d5ad672a96b49c07499470196211a2e3a9a907d6351026483ca8394baa32b58d4408919510260d9404b8fd91dc2203a8cac811232a5ab494e90c92d6a41ec4075195a44658d440a929d06f20ddc86491951c8e)) (q (ReplayFast.packedGroup 3 0x3b86b1a8365012e3b8440996b3101e204c40a91951c0a517cb414e05a44658d45e18e0510224654a0586371cde5354533880f1fa24c145c08c07102620545cb8a191e664d4c9b183cf049e04ac9328aa72902444c86493a914563db479790c126424d447fc94111f7a380c7bd8eb719b258bc96694e1090a4cbc5a28e5f2a265a9c6c492f12aca4c2ca5894971f8e264caff9693147e46d4a6c92b91702203c60388132b7e47347c68f47215d4ae62ce92b91d2636d47c24f6da44658d440993051cde4d4c864824f025652041e783651eda4c9484593db24d2591c9078d0520b600c49de56b3ad6620127e3cd89101e) (ReplayFast.packedGroup 0 0x20349119635102a4d24b1a8ee1012e20447568fd9101d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48004004000000000000000000004000000084004000020200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48004004000000000000000000004000000084004000020200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48004004000000000000000000004000000084004000020200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 74, 86, 91, 122, 206, 218, 231, 234] 0x48004004000000000000000000004000000084004000020200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

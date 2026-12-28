import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023045c8b1)) (.fork (leaf 0x1021842f821) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c64869)) (.fork (leaf 0x13a26c4681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa3144a855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc59833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c434851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x10d197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431845) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14227c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda19416825)) (.fork (leaf 0x1622b454831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xd219c32829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844e899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c632c61883)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c69857)) (.fork (leaf 0xf61ac2d83b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be33c658c7)) (.fork (leaf 0x1da1b435865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2344580d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1da2c4568ab) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c718a7)) (.fork (leaf 0x13e2744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbd5732e4)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x123896))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646a859)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f478881)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1141a1) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba35469855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4d82302)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a22c448889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x5602c)) (.fork (leaf 0x1762bc5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba56d236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ca1d436865) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646a899)) (.fork (leaf 0x13224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c52889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2744a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb255d2b8)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227448821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x10d1d3)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc357f23c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043c841) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14227c48821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452835) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7506a)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbf57723a)) (leaf 0x10e1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11218f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021e43b869) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10f19b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x202304588a1)) (.fork (leaf 0x1021842e821) (leaf 0x120890))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e23a472869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16228448889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1962ac45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x4e01c)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb956b236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xea1a432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c64859)) (.fork (leaf 0x18624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xea1941a825)) (.fork (leaf 0x1622b448831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb155b2b4)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e634c61853)) (.fork (leaf 0x1ea1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e88c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61ac32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822844f891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11d80a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x114a27)) (.fork (leaf 0x17e27c4781f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x10c16f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1722c454889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x108177) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x17626c4581b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f88e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3446784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x12e25449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbc5712e0)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235464859)) (.fork (leaf 0x19224444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb355f2bc)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3345686d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457891) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d452895) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45282d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc05792f0)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5)) (.fork (leaf 0x15e2b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x11b806)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea35462895)) (.fork (leaf 0x1021e434859) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc758730c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842e851) (leaf 0x120810))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c428831) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x87)) (.fork (leaf 0x1762b45588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718c7)) (.fork (leaf 0x110197) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10e1ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21a433865) (leaf 0x12681c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10615d) (leaf 0x11e80c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c634c61883)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b857)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105145) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2b452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c668cb)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4c821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1622b45582d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544c859)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x108a0f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c62855)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5582f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f80e)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c32863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1da394668c5)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xee19c31827) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1762bc5582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646a859)) (.fork (leaf 0x15224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x1622a453889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1111d3)) (.fork (leaf 0xee1cc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc54831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x79072)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbfd782ee)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1762bc568ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11318f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43a869) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744d895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc758723e)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a631461883)) (.fork (leaf 0x1021842c851) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x112a23)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d239c71867)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0xd219422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c4c859)) (.fork (leaf 0x18628c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xe21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x1ea1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a324628c3)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be35c69857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c22844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11d88a)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xda19426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021e43b875) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c72869)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xc658523e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc2d83b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x202384688a1)) (.fork (leaf 0x16625449883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce19c31827) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x10f1ab) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219431845) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2d452835) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10d1c7)) (.fork (leaf 0xee1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x85)) (.fork (leaf 0x15e2b45582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e434839) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc7d8830e)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd463bb8acc869b2b4c254830483d307a47aa434783d23d4a1a2c9f113de2b9a19bc98907f22b4a195c28f06550cb654a8a750fde2aa2195c82515ad0c5618a8acc864b0b3456c432386c62ce41b242cd959612a416643219df6118c77e431f9e7e13947a041e99e9e07a47a8431b8d4a278218cc2bf14890c5653d86a50ed90c4646f83108627049c0cc431191ba06620e6c1cd15950c3e3818b770e090c2645888b315cd0c1e21b8b3908710c0656988a31726228217cc33107810bde5668a7b0ed90bc6470819885df0c24569415b82b61a4c56b42ed95ae10cc21d807708be0672174cacd14fa1db2173c6a303310b9656586a10e050b861c68389033907560ea8ae503e2074438241d583aa07dc38242cd838e2b2a164ca8f14ba286c55242c5914a2e3c45442c195b629345cd8a48857f267c4d08198857b22d445781b28577247c49081b285732b2c3868b730e0d0ade08c811b03390ad64538ad285670cfc19d8184856301f407842af861e0c540ce42ad9ede3dfa111c2231b910aae1118dc68553088c6e242a78446370a152c2231b81040e0818cdc853f040c66d429b8206336214cc10319ad0a5e0818cd4840f081c6674293840e3332148c20719950a361038cc884eb081c6634209841232c2139c209195d09c61048cac84df0824655426d841232a2135c21d1891098610e8c4684b708746224253843a310a127c0d7184d085e10b8c16849b085c60a421984323022114c219180d082e5fc822904162faa122c22917cd08f632a865715cd08d640f89f3109d04460888ac68463376c6ee883b054a2b4a111cdbd000236fa10dc1c31595085656882f3004e0bea109cc1f1842022a106c5bd1599082665281c1194d081e6618cc5040b1a9c56641ff99662c8c65a419399be33840c4c18903262b2435f8aca820733440f08cd281ff31e407f8c7a8017002c6458c7918f607fc0058211043a322c0818c391892316c0058c8d18e231920ffcc4d162e313a081cc7b18f230bc5888c30801708c4081821d1896084461e821b185a085c60e8207040a0824106821303fe002c7be8f7b1759002e0058bba83ff07fc5e4421384262f4a106c20d17c108261048bf0840b08146004207842a303a081c21d0422035c10b821918be31846268c4f189230e461d8c2f186230a460b8c090206082c1038be917d62f945ec80d917ad040e5fc8bf317ea040c111423198ea3192114c22917aa06d45eb4229840e2f62111c629158d087661f81db1881084606b821b1855035e10e82230422082c1038bfb17fa2fd45f48beb17ca2f6406b8bd684470864605421d842e306210dc21b04320854606421b842e306a10ccc030006301210bcc11037e304a10ac20504222ffa102c209040a2fba104c20d04122f7a106c213041a2f42109c213042a3dec7bc8baa842b002c5dc421383fe2f1a108c20504162fb2102c209040a2f72104c20d04122f3a106c20d04223de47bb8ba88423002c5db420d83fe2f12105c205040e2f6a102c209040a2f32104c20904163ddc7ba8ba68417002c5da420983fe2f0a103c2051796081c1048f731ee22e8a104c00b1761081e0ff8bbe840b08141038f751ee62e92103c00b176508165e081ff95822ef2005cabd175d00260048b53001507ae0048b51001507a60048b4f0015079e0048b4d0015078e0048b470015001e0048b33001500160028af7000d07860028af5000d076e0028af3000d000e0028af1000d00060008aef000507060008aed000506fe0008aeb000506d60008ae9000506ce5618abf15c506765608abd15c1066655f8ac315bd061655e8ac115b905e60058abb001105d60058ab9001105ce0058ab3001105c60058ab1001105be0058aab001105b6551800a82d7211c0034169908a001a0b3c843000d0596420800682c7204c0014161901e000a0afc80d0005057640580028293200400541478ffe002a0a2c6b7000d050e35a800682831abc003413f8d5a001a09ec6ab000d04d633e8002826319ec001412f8cf2000a096c5cd000d04ae2e380068253171400341278b2a000a092c5930005042e2c480068213161c00341078b0a001a082c583000d03b62bf800681d7151400140e98a86000a073c5410005038e29e800281c314ec00140dd8a72000a06cc5370005035e29a800281ab001c298800481a7001c2978004819f001c29680048193001c2948004818f000c2938000818b000c29280008187000c29180008183000c2908000817b000c28f80008157000c28e8000815312ec00440a789720022052c4010011028e15c800481430ad4002409f8566001204ec2b10009026e156800481330aac002409784ea000204ac26f001102361358008811305d4002407f82e6001203cc171000901de0b7800480eb05b4002407182d60012037c169000901b60b3800480d70594002406982c60012033c1430001019609f800080c704f40004061814e001202fc0a5000901260518004808f02840024045813e001201bc09d000900c604b8004805f01c4002402d80de0012015c06d0009009e0358004804b01a4002402380ce0012010c0650009007e0318004803b017c002401b804e000200cc0230001005e002801d000d0056002801b000d004e0028019000d00460028017000d003e0028015000d00360028013000d) (ReplayFast.packedGroup 6 0x36d2114c229053602cc65d829084530634673421384260a64146826f1971084e0c68ce4838f094c0e38213049a08a4122840287fb010456243ad882a266456b43819e4201947914337866e0ff4563421d959e1fa410e4375959e2a6410e41c183820dd21b8cad708c20eb2004c00906e10dfe1bf8ad2865b0024196426582b6099211ac005046906ae1c08b3d070506a656481a9163e06aa26ac7f9001228cc4c38aa8860f0c1c56b44cf8e1a2b2a264c775159913163b88acc89871dcc56644c18002205225fc9b915ad12f6002884e8977228456944b981ea2b1225bc7b5159d12ce3d88ace84ef000413b44af81262b0c2df44ad91062b42255c88115a10b161628ad2894322ac5694433914a2b4a204c43315ad078e0f1840881df03bc56240f981f22b12078c0f1158903ce0798ac481ef03dc56242f385e62b42014c1b5005107260e48aca887710ec56b443188622b5a21bc43715ad10d621a8ad6887310e456b417783c205da0e2c1c5159506be0d78ac8893b06a45644073800601ca0d2c1a51591126e0d58ac8835b06b45644485890a2b62248c1c10d010bd617a8ad0890726f456b447f937e2b5a23ec87b15a111e60f58aa488e321fc568430b86162b4a181c30315a511ae5248ada88d3293456d446580122aa2231ca4515b5117e3db8ace88bb292c56d445b948e2b6a087c10f158d04360868ac688b318f45634457837e165a22ac641158d114e31b8ac6884b18fc56342718f722b3a10cc63b158d010e3d78ace8083010c0208ad10aba2b22059c2710166326464d8c91191e3194562812118f231fc634821904b7313405d8c4e8167096c63c8425158a31946348219189a02cc62743a79d020e9c7414451959e1ec45bd87b4834f069c564444f95b629ec1ec444d9a2a1c6468b444b86620b841b4444988260612089c113158d111e0da88550ad2151a222cad916821212201c40317ed096e12d8c82863f0c7c7a2443d863e3d0a212c25b1909084e1098c22838f071c61944218e0a2b2a20fc87d15a10c5e71883171c6510766b287831acd106e74089231d05101e56882f3013a0bd2202c2b3079a0f021a6c71f03ea06cc002819c864f368c0ad8da085d338c445b8e3284c71db4566425f958a03c458980ee849f1fa43d7421d8bda1eba108c7c30f6101962558a2f15a5018e03280630435082602c856f158d072e0e58aca840f297452b8ae683ff2b5c14484e30865064e56685bb05d1056e0ad819304c61fb456541938fe22b1a0adcacf04be2b343fb8ac682b316ec31b411795961a941a64103836a151a07fc15902b62b2207ecac702222c3c08b40d787160e1c57240cb9c620c9c719400b83fe10140818207042e3304104824f0326002c06b8211043a32846478ca3189a319407e8c4d191e307c0658ac481fb309c61d80ff189e31346488c8f185e30c407e861f158d03fe6248c37188e317463880ff190d064e0c98c5718ca31b2127cc65049e31c4644800b194510160c68cea83ff33fc67e840519da07fc6774405842e32f4149829f04e70634674421784e6101412d8c89042e093c6394405993e096c6418c7918f632746488b1d191d096e10b8c6d18c908661058c52842f082c0c98c588417096c2028407042e0864201820a880f084c6124405838e30d2201c40508062b1c5f9856f17e91016569840508062b1c5fa856d17e510165658bf500ba2fca201cbf300b22fd2200cdaf000e36c21ffcde9000a37aa1fdcdf707f637dc1678df887f72b441fd8df705b637e21fdcad310ae37e21fcc3f9158e3adc1fe8eb487f33ad419b8eb687eb0fe41fa8ad71e32285c78b43f995a20fe41fa8ad71e2e286478c43f995923c5c24d8f1887eb3c5c1d98f18863f0c7c7a082151e7d0c7e56b831e84d73d7c0f58f6084c33d9c0048f68849f064c62e826b038e084461c419384c2064c109824e8327071c61b418d99be063466f8193159e1b14670418d959233840c68ad887e72b3435287e30ee908e66b282391acd0bde56d82f11489071e61780931861070e56686a50fc60bda035cacb038601ac0e341db83b606721f3cadb14c229321f1c77f0efa0af21f0cefb08d63bf2197cacd158e16bc31c812d0ee504f6565834d027a1c1a194c32f065206721eccadb148a2e5c52642fb842a2b5a0c4c1890d8a2b3a10aca6309b22b6a051cad105f6085456b843b0866028c03b819c84ab1f3412a8ac887af2b240bf805b959205440e781ac80b3016c02c8aca87ab117c230819c879f107420d8184879712242498ae4878f230446481b282532b1c31d81290c6d0f1604380f087873bec4fb8efc877324b449981b28153000c0f980a900e50a3e272828f136610d21d9c49115b10eb60a98306869b1c0c565405b80b615c4569409b95962b4c1a684a9059a0c0c0e1809b00d60672178c8e305e10eae42c819887532b3c3f287b4874f249c49281b28747138c1af43a186222912182c30515a50e7e68d8d30873725f44a343958b5e1dca1c9cb5b0c81045608a8ac6870b2b3c35d87b886ff20e45168300862b2b343f985b506290df634f876c86f311c4572437793ca2e3c4f443758d121a021b9cf2b03ce3cb21b8ca9515510db6740838f1d05083677d8efd1402280c0d940938126083456343599caa39a21a9cec103c63b0a1a3cf4b068d)) (q (ReplayFast.packedGroup 6 0x98c2b382e68b97168c09d819c8b9332440908c8e82cf059c4f445c78bce17ac0cc405380a600a6019802881db116407684528b1f0fac5698337057a163c2a945c5942e0ecc56b4169883e05a423e430f861e2b2a2e1c8350331059e0b389e08b7f19443278ae68b7b01fc0ce45b78b6e2b32235c99308d516de53d85768b1b1634256431d863a0672243c48715c916ce38881b28b633c0c78283211dd63bba0f2cd1503ca345a2d6cd650f16359a2d5c44d1a060a921f1ce61072b39d4745426b959a0af41f183948417319410541c784d601040e345a99c1e38922d3cd150e42345a2d2c4b9004603c22d1c083071a0c8a2cfcd1503ae345a1cece81073a3a0a2cecac9033a14e401c85728b373b7c77745999a76350a2cbcd650f1e359a1dcce8107723a0a2cac157087104fe261813f04c5130640c84c08b2707e40fd81848b23372c1958dcc87bf3aa41ef8eaa8b1f2b4c19b83ef058a158456344cf8ef6133a2c6cb59095515de566877d0aed04ce6488c8f026604dc0ce458b8922066215dc1b305761626416891c899f1e04573410b9cf23a3a082c10b020a133a2a2cdcb0516373202ac0550a890e961d2819c8b0f350c6ac437f8ad60dfa2c2c54f0331160e5638983158e16ec2b58452828b2b3434c877d099105060a281410991139e56686a50b762a0c13142fb89ce0bea2a6c54d159916063e183848aff02d405b81848afb019425484ba8af72b4424a803f05e515e60cc855f020515de34e84c88aeb2b1401c813701e5112626884488ae72b2424e8b21035d04ee143838906cd04e609d813915c915c63658187008515be0218b79096d157e36486c7033115760c181848ab71b0c36081988ab3153c081407b958a02d403d4557825604b422c45558d8207022a9c1b3057a20bc250454d8b5e1dfc1a8c35116ea130a10ac21509a211722a5c9f313ea06ca01ecac903a600f40d4454989ae112610a845a8823104422443c5958a09441e2454784b214e404183228a8b00cc05b817d0051150e0a981ac8a830c8c12c81ac80f72b14128807b01e114fe140827684b3073c0e982e082f705ec0c080428493092412c84b68a7b2b2424c81570a77069459481a68a73073c0e9819c8a6f021c1af44e595a20a2424c82f2842b08542728ad68a6b00d40ca80288a67179422b4531933626740cc43dd87ba255c568452f9d1e0db2296cacf0d761f0c22f452b959e1b242f98042859308dc10f41eb92a607ac3e982c881f32b1407c8b0901e50a6e7688ead053514a67438e988a4f397473b45259cba39c2291ce371c9908c61188e2089d3382c71043fb9c16389a193c32707f513866b58d808807100c6aa44df9a7e355226ccd3f1ab50a5e14b8d30831b0634686440199e634321ffc18d1a0d0a966798d0684df09142008e38848b08c41ff8e22846308c4122826f054a374a118c2311c19091626c824509d2366226cc41509c2360a20ac41509be35b220ac40309b2355a201c403082a3502201c297080634ca14bc275052e347213ac18d04ea3422108c0b90d9202c42fa824f158d0636136818d19e906460c88acf02fe065c1088ac8869b1c6c0f6834c8a432b3c36487e90bd21eba1facaa10f3d0dce55085c2855b2a7c3ec4269953e288a133ca9f12dd084e13482668417082c63f821307ea325a136c20b04da0ab4640431f86e60c7a275c37309d50fe61fc84ea8a3f3be4784451d9dee3c2228dcef91e0d146677b8f068a2f3b5c77445159dae3b9a286cea50551141e73f8e948a0739f474a45019cfe3a4a27fce7d1d2513f672a8e6a89f738b472144f99c5e390a27bce2f1c8913d614c8e168447363411144f39b1e088a278cd611aed13be6b18d78853f34e46a5400b801634a2149c00b1a4d082e149820b18a90a4e6288c6a84c33d5c13042739eae3d6a059c0b31a2108a60598d0e801702cc0058d12842f08a467b40b389de09cc14f82930166085c65f44ef845233ea276c22919f109867ac826083d33d340f4431f9e7a0c7a275cf3b063d10f679b843c86e73c541b943f99e260dca155cf0f05550aa675982a8854f3ac415343539d5e0d4c1fc8eba86a70d4c76344019c3e0ffe1188e088533376414c42919bae0a42146cdd505190fee6e8826e84630a941fd83ff1b9e08c46ef43ff87fe37b21fdc3fb1bf5088e6cf822284a73674129424d9b360932193cd9704890a9627482a5080236541938da4880310046d944e99afe13866b484df9aa6136669e84159a5e100e68c82979a0a09d60c68cf084db3254109418d87ea063414b8275196e324c136418d831a338a1facc7d055b314463341c797ca071a135cbe3038d0986156826104d63d92130c2611ed90ab615683f504d63d8a1fac2611ed50dce1b98f2907ea3c7a1b9c3731e650aae1558f2707ea3c72155c3731e610aa615483f91d7d0aa61a98eca854f0a9c1fc8ebc854f0d4c764429b85360fe475c429b86a63b1214cc299053608c46f3429b87fe37d214cc3fb1c050a4614882990462379214cc3ff1be50a461fd8e00851b0a3414882311bc50a461ff8df0851b0fec6ff426f84de0a341188de0851b0ffc6f7426f87f637f2111c22304de0c9c6d6426f880236ea129c2ab04a60c9c6d54253880236e2126c2a9049a0c9c6d4424d880236da122c2a7048a0c9c6d342458802) (ReplayFast.packedGroup 6 0x1a2668a8d171a062cc468046859c920d2472346379df618dc77e458b8a62162a341c2fb14be0d8a329c6530cb206ca340c2e1070519fe564804104a206ba33ec5bb01d919ee56787e30d96010a158cac5030a15fc15846798316014a33bcac507b600fc12f448395ae12fc5c584828ceb17942f481988c4f33bc2008ac91a3e34842cf8d01054918564ee8eea87a70f4c56841ed959205440f681ac855f0184113ce8b1d1a106c736852480bb089c0228079055d016602e8059158d18466b282331acd0d9e1b28b0d06cd15163f280428a2b144456c44ef89de353c6ae4435929a23444a342a9855210d2146c2a90a290936126828c845308a469145178166349221ac4350a2d0d4e21a8ee485330d4c7438e9e85230a442a282991c3117d61488e148aa70a44709435386a61852153cea3054d095e12b8ac48137154c569404f809e026a2efcadb0c3914de27185368ba7097431345a18d7a174a197c32f1591154612885de80a702b4029453f958a153c2a885f51591130642884c088d711ac56d45358c222b6a299c581159d10362d0853285a30b4429a42a1881a0a8429f417d80a205f231bc4750c6d07160e28aca8adf15bc5674401882a1002339ca6508b919c653e845c8cdf297c56d466d9d420a9a335c8cd15b502ee05d8ac48cd32b1c0898b0102290f7e1ef851482fb02b40be80288adb09d414b839f0b3e340202ec05d0ada2b2a112ce8b00c3185474e8352808f011c03082248b671c542d94667802a004c0998ac48ccb1f945634255959e0954259466395a60ba456842e39c620ba41718ad08a5338c45a18e32853714a414d4661959e1aec32fc7e308bd0eae42d83aa88672b4c4be856b08650b6e56481af15fe06b207bc0f715890b3e16d82cf15a6215c5684045844201141134657959a353c20e8d591add09b65628c6504d9195601c81d30361194646d85b908ad122e5678a99033217c402144878916121a2d6cd751a9e3562082c41f02d204140d943e18b5a165c0d943799df63bf41f08378805b12345684027804e00b407741f383de07cc572463788e6067450086368c9f10d4771464d9592060c31d4631810e18c2325cb3506c519262f985f10331191e143863e8c8b0434589810e8c630f744a6836286572b3c2f9863085731c6415c428b85160cac568463f86ce2c241b04631818202ac31f8ace88ff1f94131430588fe2b5a166cacb0c62013e5698acb009e12a4182802f0599190656b8a5f132611fa31dcac9092a18ea295c52b159d18fe3e1855b096511fe25f8b6f08fd18f60018397033918ee01f81a68c73024c0e14637800606ca051cad115ae0a24051463594c22942319c4a915a5072656581c91602072a318c057013518be568803b07b61862316cacf0f861142314c1ef03e6035a313cacf02b615ba312c3dd129a0d7a311c623159d14ae3f1852a8c471f8c2964031822200c408643138be60bc2074c0e902c20c4a30fce1b15a638ec71e82e91c0e13a230eca7b08c5186e078803701e507d668a8d1703da07d40ce461995a20a2424682f28c0b069c038849c884b2b1c10c8b63084901d61108075044917662b582188413047408f8ae480bb01741048ad283ff2b5c24681fe8093012401b821e86332b6c53d831884db082c13685c918f1170e2f486c30ace1562286cad3159628b417285c306010d76286835c8b23021c30284e30a1b2d141af44ed96820be210bc5911a062b2c5648cef0b3e085c6858d1e87bf0f7c286429b8bb20f7c14d435387be0d4a20ac59109d90c9e2a28326851b151414641c78b22071c20a8d868523151414844f58a8a13d2114c5910451185e2c88216831b071c2c8818c8167164405942458b2215140e382448463071c2c885450461100e2c881c7080509be0e385910a8a09bc72643ff838e16441ff43f9838e164420a8d80852f16440e3829684eb16440e3827484db16440e3826c841716440e3820a853f002c14f438187020fe218fc381063d13ae1c084ea85570e0415545178bb2145a28ac5d90a290a9e1ef82a685530f7c75382a88c2b176476944358bb23b521eacad7033a0f541438434804b069c01281ac849f093c56740f781ee2be425c44c1906a1302309c8d311aa0662308ca7b08d7297c235460f958e02c4089460d8722182e04f819c838b071459581cc8a7b2b2401f82510a79182619882e1064500d656283d1006a03c2303cad30ad628b425d43999aca08dc6b3439187220e645724605810e138c1ae460395b629f42314601959a29ec35284c88bff0f34191425b84b62b121f1ce5906da0f8a2fecacf07521f945bc87ae8bf7071c2c88275073e0a5c2268d028beb094407845ef90be17ae4bb89468bcf2b140798b0701ed178e56c849502fe12122efc1570bbd1786562803f07b60f122efc03f093206c22eec3171c4a381470742f9879a0be22d8c3811dea16c428f84eb0556175e0f4843d068e175a2eac85110aa0662149c0871589002e2c882930bba34042ed85d500151776114800a8bb7167c67645d995b23b341d68ece8b2332cc07f8cb487030e0456c41c7838e2b122a2c5450b222b421efc3df1589175e7ae82608bab085c05945d38bd615942ac45d1889a33ba2e7cac90066123c2e6c157034d150e093812508a50cbe0e7854285cf2b1c56685af065e))) (q (q (ReplayFast.packedGroup 6 0x504264410d85a6043239acad31c360ba4291414182560502399c59707320d32398c5b912391cbe5698e1d062e1c4a396c3ef09d915b652f856c8b9b09442e6472b86620f340b3c3ef01620f020a0c9e902ce05040d943e187c2000c342426195221f1c22f41e983d209821bfcad313060dfa2c1c0b10b05026e4be87e50a9a026a1cdc5ed0735026e56982bd0136158416247299d160a9a393c5f51c511c9601c81a88ad32b2c2af81990ad21f8c08b47238c0a0672137cad1059609ba349c6a50d25195e32b852e8ca732443298c8e8e43082c152471f9c521c7671f85d68e3700fc1e880f08273324409c8c8e855f149c1574693950620e434942778db209da27ece7b1d1d0b4668a81f11a2d08e669d8d4f05a108be6b28d67047208ba1a6c34d1a2913ce77d89f71df90a4627982908447088c14844f589e613d2139c22309e907a60f482728497092c27e46d98496399a2ebc24b1cc908a611485d6816702cc2eb42539b16094a2bdcd210af5080e1e682028a8b151456746ab8a8a2b3a127c24f159d03d612b80f4817f02fc56341d183a22b222e1c6d915b5155612b87d684f309e4355433390aa170a150c9970d4615520e9c333054101ce01c811b03a6012c039446f88da11bc15b460f929a17aa23fcac70412183a1fcc6a3064d00166488c8f000a04ca193cacd0b7611fa088c2b7022103b63f280ec85a30fe4193424d85a23bea0e3c1c704991c661cf84d88e2f2b3454185bb0fe61a941314395872a0a9a24dc1ad15f2126a10bc2170af5189e313857a8dc738f43714715856e19a237fcc91191e1bfc09945458cea1512206c5b508190dce1b984ae89c3138419341db9df63bf4106847508e6076a002c0050ca51afe1f786be8d2b0d4c77944e18dea138221ece311c661a5421e461f99de2b245658d030b3e112a294c6e30a52187a389ce250e011c4638680b10cc91c3605d80b90085132e26584c704411c2e05d824300851b6e564803f0db51c2611981768e0f362412947059df627dc77e47039a3e15ea1a6c34d1a2d1c0671d86e28dff0784329423d847a152a225c2a5073d080e043844a8403080410181848df7010401f847c85a30b4477e46f9873e351237ac39f09bd1bce7088e248de338ec3718e608ddf1a1400283e08dc335146a786571ab21b82376ce75044914be6c2824c8a0f0e7c6a28d5884ef39e4283852f07be19b428c864f1de63c0c15584ea821b0a7413b40bf817e024408642d188e611d40ce40ad811e19a2028c051015a0b42375c6750332159c081424f8cea093a374c3171c09148e274852285e72b441e882f28adb15b456b46458c8a2b1a373cadb14ca116a2efc1fd0bbe2b32248c69f092110de21b8ad68dcb12a456544bd940212f22e8cd0115960ffc2e846d38ad2040a1a2c98712ea0d1231ec05f03390e5e74083971d0517461cf85d104b511964c2846487733a04741839d0c7a0ee2342cd65046e359a2b6c1570ad9070635181c0846308c429142b595a60ad45ad84a0887b22e40d94347887a0d1a2b6c2fb14be102212dcd2d04b615b22d8c6d30b6117ee696825b0bf5148e3428522838f096c69681c689fb1a1427e43598d0a0d620c6c25b031908c612d8d2d0461100e12d8d2d08050ffe12d83fe87f3096c69683f8852f096c696829684eb096c13a420b84b6082a1cfcd2d073d0a7e696829e801734b40058d391a9907a636981e8868f1b4c1a346e38d0a39422ebcd2d1a6d15ee6968d3484971a1472941d1849607440d6439387261162137cad107a215ea122cd2d0d0a096c12285230daa09ba275c6d309d6175a370cd711a76137a36fc3350d1908be1178ae48dbb2b6c530845a8db712640d346d988ba2e7c346442b829a069a214c42908560d7a36bcadb11a219ca36ace1b0a523872369cacd1e8e2a147a445ad9abe16b2224c2bd078e2b4c25182d705460fac185443b89a22b6c17d84491742117211bc2370466067221bc43b164a10da17ec02b0339009e01382fc8da3193c77946cf90ba217c0cc42fd87b60bf22aec18b0ab91b36270832685fb00ec17e430595ae27cc18243c196820f02358c3db0d61196e6488c8f0cba196c57346c587e21afe05883c08d7b096c5638c7b0b9209d235cc50b15b109b612d826c8d6f15ac4c188ac8d6b154c714459595ae123c2ca45a190b61682359c5bb1239139e56687f309cd1ac614485908957010401f84aa85db2b5c0ce828705d903e6562811b01f10ca671883291c651abe1268d6f1b091ab60308ede8a2f0534204424d8a2e0932193c517064d094e28b825289e7145c27942238a2e088a122c517048908c628b823084df145c137437b876e0eec1bd4365833a0b841418364805b214c0168ad88d570ccc14ac29504ed03e6562803901f11aa656c840b0d4f123c24246a195b62a6446c846288c32b5c0aa846108711a6e20d8e6c8b3335cc2d6841d0b311a66563805701f90eb61d68ad88d2f34543928d168d2b38c445f8e328b07160c3f98ac6892f125c2e28ad08d2727845ce89e28b032b3c3f1862316da160231bc7f30d4a1de218ecefb1dfa280c31b40cb9c6238cc065831c81cb00140d940df81be039417946919c620f1c719468f8d461242346c34908c51a2e17d84d108d1145e6c982571b2102ce28b80b30d12342a059c0b31a45) (ReplayFast.packedGroup 6 0x2b2c5648ad902fe15f41df8749075a1d941d68ac50c6a021c1e2825100721524231833d079e133403a807c8ecb2b5c20784628e9311142478ad71326142c231464b90be17cc02c855915922a6446c85ef158a0f740818041077e0f122acc6c30ab1178e187806509090b96565856b145a0b92196ca290659162e4be864a856f2b1415b85e30339031e06380c301fe055c2c58ad6865b261c19646e785e22b6a2fdc3cd0b95165e5648153039e126a1b2cadb0c261b9a12dc26d06c906062fd825b1591035622884b3096e2b2c0ad8057043606240c08ac881a7035406985c90ca62b1a2bcc597159915960cc85650af108a61148d150166185c6778ced165e345a347cac5079a25b219cc33911cd0ece56b83b3144117de05d85f680fb01f456245c78756171a20cc0bd0d1d0a5e14b84188e6b1cd456c41fd869207f2353c6a715b11d163a48ace89631d94567415982b22b1a130c261159d11e603284b088b72b6c2348b9908b50cbe1978ac885870b0c56c42d9943611e202ac2d900a919e63a28ace8983234c26042dd85ba19e2385c61f0e150e961d28e80874303040638adb14f20e823c2c50b15b11d1e008800d03b9183e00b801303b903c602080f08ba324d42c6409987120d9c04c83828b7b10e42de81ac8617232c307402186160084181453b95b629ec17b444b8a762b221b2c5d108950806100836485df2b4c1778b0506150e8e3a38ada85130a241d1478385ae189a31ec63d09710e96741839d07491e0653084688b7b00942de477d851214da13ec27d06bd1dee56383f100ae00c203ec3cd00fa1dec07b836300be182a3bdc3cd00fa0d7a3bcc23702a2087a362cac904a2055c26e8b29034902160428643871a0d8a313c3cd0d89114e3bc8ada8243114c09086428b5716ac31347798ce22e7c30147778a622b6a1b2c61d159900ee1ed803b06c9133e56684cf06a11dd617d84d708d11096563867508491dc60c386cb159d112e6808acb159233b4226844a838b1dc410f807900da071235bca2d0d6d0b0656d8a7b05811dce4c98ad688331064297477180d201c40e2476f8b4a0b822e6c8d1050e17320e4cacb033a14e403681c88e4b1c940ce45e3810603da197c17f065d0b0e25482c30bc51db636584848ec72b5c24785178a2e2b5a2b8c17f0ae22b2a39ac4a90d4d1b8656787bd0fba12da10ecacf0abe0872325c85308690d8632583608b5710545658d031a1616aa350cd43159a357c2cc4693945a1a4a2e3c1990b8e156234ccac9091e055c29c817f09350cbe247832e86d30a241b443d392c60f4a33bc2b701ed106613684151a161c0c37044178832105c2bf44eb869202c41e881fc83cb0aac0f2423d8a26142c1ec4119958e152c11e8561043102b656381190159126e24d8ac883eb381439a41e58c3e13aa0eecd151a2e07d4564844d159607940ee461d95b6187230cc06900e207221e4cad10792186217ec5730c0a0bf22e7cadb14f21a822e6c349071218fa26ec5cd1591121e56482510b9d0cf619e868c873f123c56c41fd91a20fbc1e041c7958a021c1288676823f09b420a8d0b0e060a941cf86e11a76353c0e3411d83fa15ba05fc6110009025e16b8096813b156c3a44097958a187c2858adb0eda027456385d307e2015c05f8763012e12a40588645159a1a64049811d023e046c22781c3075a04340c7850900d6111424384dd04050276285861f013a2b323b6c50b15b6187c566844f0eda26844cf8ac7158a19241f880bb05f11db6285861f013a2b323abcadb057e1d5a347c2bf0d1d1dae0aa87698466087a37ec15b0df90b2604082c8821b0d0c086471b958a094438d476786b213fa3b2c7e50add119653f84648ec72b5c30f850b0e862b3223cc7cb08f116ce2d9870e812f0b5c04b476195b629943a3475d843204a411e475794f20f62186c8f91239027656d844f1342267c28a86750bf9025e56284a907d6142c56d861f159a025c28a86c30d82184c18c830d158e015c04e81890d7602c40ef85d30be20be2186c5e50bf9025e3ab84a9159a142c30f874315ae2b6c227899f13422b1c1fb8057013a145456287110eba025c32485d30ade02fc3f1830c8ebb2b1c1fb82f88eaf142c56d8acd0c3e113c4d0899f0a2a1512338cadb0ce107760ee819c88f3257c23c467395b619ca23cca9114b611e203bc077043d0c360c781de812f0a2c04b827f15a2253418646a782fe1a9a0c7c195031d0c365688303061a214c45b858c80df01bc03f81c88b1b163456846fd840a1bf410d45ab8b561d4e2ed87028ea33c2c155423d93de27c411e474f84ae03c22d5c4010e0616ac2bd41598fca05620efcac700d6044204ec099013a0c320c7c18f030907660ec81df03391d263e187448983267c260474788ba2e8422d474589662dac22f41db83b62b4a3a1cadb1326113a129cd6f04a5187e2898ad888f7137c136861e88ef11dc2858ad888ef2b6456d8acd0a26113c4c98ad708f611dc56481570812138a0edcefd03b6270c45a82b487f32b3454183f88e3f154c38f4741845a05da39fc09306a30d44566473d8b76130a04dcad310a62b3404d406580ca2b6239dcac518ca1af22cec00f001a00442ce47379c7e092a097c12f0325100e11c84030e6d1ce61748e068e6f107436642d39592094431d414184c6)) (q (ReplayFast.packedGroup 6 0x19f203bc08900ed0d3620086f50cce0d320cbc189032e2b243b88aca88a70fac2c785d515a510f6564848f004900f6564817f092a00f2194cadb0622114a18bc691087a2b4418b8ad28197032c19486628f172b44165839e8f132b6c46e86028bb309b42ec8cee8f0f1c8437a46c39a021b0a37ec71d0b1a1b5471244c589861bf426243c5958a0f341e2404b958e046c02547859ab209b46a1460d875a264c3064781875a08f22bdc51115b109b613687030af61a24152477b93261e1456d41cd958e0fc45638ad315961dec0e6477d8d9a077437a47798e321cf426c4537879a14da3b7c7030bb605d2177c6f50bb6100214ec29d05dd1d9619885ca8ccb15bc56440d581aa199425b475d854a1bd23a4c97711b6247239ecd4f0de91cbe56687e304c51c2656785ed07511b661988609027600dc0ce417582ea1c0c2bd86890e411b0e3918d0b0af6176467787208beb0adc37c8cef089a1b0c67644f9853e13e22ebc00b082a13bc389872e831b1c8c0c6458d9c82175a2b2ce410db1092e720824a89ef17d427b45538bea38aa297c55309ed137e2a98e2a89b335c429742298452351a059c0b31a8d10560598d48801702cc005418183021362200c18109bd0ade0c08d4484db09b4200420b84da10520bac20b080105c61f582b682df05c40b7817515a20c24429858c84f709ec56d40c7817a031a286c6750ac90f3e1e7850c801329d400446c58d8a2b622f5c511159d12ae2558ad88b571e0456d44e594be1392166c0bd05990e4e1c98ac68b33214c2f542239af6340c1148acd1a9e1c2413682230b56166227cc4ef09f11cbe383822289f313e411145998b321c1a391c20b08291c4e5668d4f083a1562343c0c30d821a1c20c45999a9235742cc450d95b60eb4208850d15ad1c266a78acd001613c4277841d1a76351a377c50b15b10b9656586c715961fa417241f583ea2b4232ecc910cba323a050c0a10871002651480088dc7142c56c46478712191a312c21f08e308cc26443a78b1a0e9a20fcad108e2107c14586248dbb162c2de42278a4e089a2b4cacb145a15a236dc4c10331162e05084088a93142c30f876081db2b1c33a80ec84df0a2c410826e88bf17b454c858a819f0fac27640c9819e03243f186a50a910a0e5648283092a1c8a138c45f16da09c2362c48f02fe1112185ce590a4e0c2a13bcad315a20ba470d8e050aa638a471f824b1cda383c71287010c3e09da2a6cacd0fca1532361c59f159514a639785290e0112ae25284aa8d731b2c22244e98e021b8c36a84e88d6f1b34359c7470d2e1bba354c3db0ef9192e1ed827c83272b343f9869f0325190e54186b285bf0afc56d41d385be074a31acac9035a123c56c42438176090c021461b8f162b32232cadb119a19ca1c8ca290fde2a5c23241f783ee0e42306c73515ad03ee08d803901f517be53e873c880f1444567430395a200fc24a83d10596101a16acad3053a0b5418145d99596340422685b289f31a84383401f94be133456b401d803a007c24e425b84b6137a0e7c1cf02a21c2227bc4f709f21b5471445c38bb22b1a213cad30ad628b4363855f15a625f441a86cf09750a9613682a482bf057c25d44238846109c24d45b39a161c0a2bec0d70c7d04865628121097115de35d86cb0d522b2217ec5130a22010a0f8c1f10c1903ce079861b05f90e1656787e9070915666ae8d728a972b4c70d82e90e25152635d85b28a7f0d2419a85c2823f340c5658ac919de047a286ca7b07cd139617d808706bd134e3ae8ac6826f2b343f285bb027d03be09b80ee823f167c08f44cd9592055c36d436185c20d82263c2fb09a60e8a1cfcad107b600fc272410d8502043214ac331027509ee15f839e843309ec14a412989a2172a041c0830c8504260948219021206ca25fc54b132612fa256c42d0b95027604e8ace8957102c22241a3959212540e781a8833f33bc676819f034605da237c3890ef20b82225c33712fa0f02223cac7130605621d3cac9095612b424b844a825713240958262874b2b6c4c986dc859b02ac1d58558839b0b34569409b959a026c3f2857683972b2c0e58b0503990826237820880070e9c00183a487fb2b240bf82d287bb0f3430442b795a62b2c19b83ef158e17a42f2856b0a1903f61e682b68097012c07e43c9893e129c572436f8ede0d8a051c1cf02a606c203ec2fb098e11a2018c8d912ee217c1b7803115b2144c4a3403192720f741b7807d07922b644c9851115ae028c02c856700622b321eec8d90d72180c56643c995b20f242888ace879301f4568885f15b21b0c56484950d922b2c0bf88d901c620e44bb857d0a1611141d686031599028e03e8ad106de217c08183fd15b20b2c1e4403195a20b2c53c88d90086111c0ad83dd15a2123435c846308a619c41d682fb077e0edc01880a2888f2b5c2858452873f29e4231436f8be62b3c2888ad886170db4745407d80fa2b3c2888ad880fb0cc442f8a9911b217cc2f78ac5061601f42668ad7073e2b1c043864b07ba17fc04380c1015602f4058853f088e1bac565836f02b60974021439f9072030405580bd06661bac564886f00820e7c35b86c515950dbe1f7836f0c89133654c88d9132629e456c850b08c501f654c88d90be617bc1ee885f107225dc53c81b5018202ac2af855b01c6) (ReplayFast.packedGroup 6 0x5845688e051e6a13dc73c8e0f06b2140c747854b07be16c2016cad9005a026c566402d958a00dc01686b115ad05867028ad115a6386c174871e805b2b3456c809b15ae2b141d78acd00122b64252806f006e187c56883cd158e0cc40b3840b03a607ac19583ef0c46142c53d868705e2117418c843b14ae06fc2f8818f0ade1b842e9802c81cb021c1ee403780de2b341d78ad90c3e142c01b840d0bfa1d1404e85e90d82267c1b24037806e2b641d78ac5158e13ac2a44037959a01bc56c8ad1075e00dc56c861f158a2b1c1d7850b14ca0fbc05883a311a213b2037cacd15b201bc56b809b8c3e142c32e406f95921d4c00440378d0e103404b8ad306661b6a004cacd075e2b1456c861f0a16197456b8037001201bc34385fd0bd21bbc358406f958a002430f8ad90a162b3432e853d15ad0026566841d1a9e187c01b8c650416002c278854d075e1f942db831715b2142c32e8edb15ae3cd453d8eeb158a35ec5688e0504e601bc74b8b4101361a1c31185fd1a063c2c05d85e50bd219d468586ef06320afc310834902c201f42348415079a0be4067829514ba1c4c35f85a3066e163c5698e1b03ba1c1c63c831d0012289413584fb04ee0b1432b84cf0f29026e56c806f16823a5c6bd8acd083a353c30f803718ca082c00584f11c0a09cc1d787e50b6e1534285865d1db62b5c79a8eeb158a39b45648cef01fa05fc20a85970e260014383852f013635ec566841d1a9e187c01b820b001613c47028273075e03f420a87130e0e14bc56c8ac902fe167c677806f16823a5c568850b0cba3b6c56b8f3514f63bac5628549047a177478588d3075a268430685e90a421aac35381951a0603ac032859d054a076c37c865704ed026e72c836d079a0cc41ac86bf0b4613fc63c831d07be0adc28c86570c1239e4747866d0c9e3bcc7818f0b03c901be56c83af159a29ec01b8ad100de187c285870901360eb43ad82c081370ebc566861f15b2142c01b87090fca0dd45bc8ac90cba1b1456b406f80ca12a404d40378c3e2b3456c83af0a162b14563803700de0b1a01bcac5158e2b640728331006d03961f780b109d901be32e8ad714f61b5c3584037958e187c1d7817d06562b642858acd0d0e0bc45688623044635ec63d87231a06342c3b784150e261c1c702852f14f61b5c72c83591cda0db427f865d15ae085456285c91db6191c01b84a915a6386c17483cd0d6a168c38e81dd1cf2319474785bf051a195c70782a6806f2b341d7817d0c3e0cac56c850b0d0e0bc418c85f10ade2b1c2e98ad107de064437083a314ae18741d6862314f61b5c32e8ad7042a07ac562802d8c8e2b4456380b10762111407280370096077c2e5802d00b2015c0378619058a0a3c2e8417d8c3e2b3456c850b0cba2b5c562853d02f90b1e16582c7066105f65628ac715b20c24566817d15a20ebc5668a7b0c3e2b6428586d71c0a35ec564859f18f633bc0ba873b0df2195c707836d1cda396439184150e261c1c3048e791d1e175c297835909fe197476d828d054e2b5c247817f08890c261f780b109d905f61d78a7b0c3e2b642858ac50cba2b5c564817f0b2e2b1c1d6848100fa18740be85cd079e02441fd42a78c3e2b3456c850b0cba3b6c56b8f351dd62b1473684a90a963c2c1f182a70c9e3bcc28f81e506123c0a1d7cad90a162b6a184cac707de02c40568acd1df63bf4126831d08e611d4025877f07f6056c39f41cd9c1e152a094cac902fe167409441958fca092207ec195042d03960ad87e706120732027c48d095500de5638ad300ae2d0456383ef039a013c1d78036802b169c34b80e4801b0054009800d158a02c407e4345868a134a163c3d10d7d09fe163827e85e7386c56987270f2d09fe01f849904fe0bca17cc5ed01760be21fdcac701620fea3cfc3eb05f11ab663c8402881b235420645299c223894294447f830a024423f42318e7208c22d8c66d0c9e16c41f186ac8c37359c30d8d648f37005c00a80ca8f33003400780ca8f2f1c7439c86088ea72b64252840b0d89197656d8a7b07d1071e70781c71c0918863a9826c81cb03940ee44cf959a1f94648865d0c42133a3cac6f9056e0ffc67786231a05198e3318ac68c87183c002416b82d6190a3c9cc79080116fe37c82b707fe33bc68187c30cc111662df84588f0f2b2467685a70f0d1e4671286fc8bbb17742d5478f89d239823c6cd0b0edd1dc63d583a10ab5128603284a909411c6630f8511096d1bf63808564839b2b4c16b81cc80c31c9c03046099c1e1bf2087c6f90e31023e06b85fe806f2b1c1f78013011e043c00680370c111bf62a986fc8ddf2b6c30987608db31be415b87470c1e323c27186d88bbb23543b045ab857e113a1f4cadb132616aa091cac7011e048c1f4810e8b87238c298436989c60da2113c7e90b85066e3778742832b1fa42968cef04d9062e37783d88033142c00c40618e3a17742c6401b844e018200cc19b159e006456d8a9903162b240ca8acb0cc22b3200ccac50036006414983cd0e9d173e1d685ce88c3106c7368e7485db118417645979592123c2cb41f79a2a345c16881f703b91c563898d3b0d41137e70784de8d2309440ab848f02fe1952094cac9091e165c094467d95321c221fdcac707de1c5218dce1107f50c2e53d831a844f089c18546638fca)))) (q (q (q (ReplayFast.packedGroup 6 0x116663c8ac70dea190c177422586da39b437e82cf0cda0aa4378822488772b6c3098534872f386c3938396831b063420d41d38c120d641ef8519058207a415b83af03a61b42112ce75044a187c20dc6950a3a0b0420d81e8885f0ebc15b441b856e0d361d783b1069a166a20cc6af0d66043a207c66d081b1b441d7434d87863b6a087c10f0e7a1362163c79b0f321a1206ac10b0462106c06a41d38cda042c16381d306990e5e70d8ad3072e0e6c1fdc7390b5108e670d8ad30de608e21adc35b1cb10e4618d878e84970e4434d824a805b386c01643e386423bac2cd434d86361e3c73a42398dfa1ce41a94119869a1ce41a740d59cb21bc2062cacb1a06167c11c40159a76035400a40c3817a030a056c0c1018a0462004c20b001202b21dcc6c30e461e321d8cf050ea10c7e781831e875f3c0c3a843a79c22154a160cf0b05810b3639b82cc8497092c166435986b20b321cdc73709fd0e5e12584fe872b1cdc2804391849614020f2c1e50b590d4e2748564869f13a4731434d8e02398a195c257048e12ca078c0f11589001e0038ac681ab0cac06a42b3869a0aca1a2c3a7158900ae0158ac8823f047c564412982522b3a177c2ef04b509fe13f8ad080fb187c03e432b813a17d2187c70709f20d9204ec09d01590c2e01e819c85a3383c3c842b39596340c159402b891e10bc0d340238056008a167ce6d06da042a159c59f0eb906360c68eea84f72b6c13d8462835306a456d42ab894615da0c6cf0b0ea63b6430f8edf068a0f0c0c6427b973e1172010c2a3004104be0978310828b1f8c0a2426b9cda0db41ca423186da13f2116cd3b15ca08bc16884e082832b343f186a5145a0502113c55f0e1d047e67781e51a76035408f42239a7633b46a78401159a2b2435b8238841b2b5c20581fe830317bc5664023804615ca00acd3b19da09b46a18ac9030209d435783991a761de435785790029081e159836881af08b406b41a580560692061c0c30631071e68081c71595074e69d839d072e074c3be41e79a7602b46a18d0115962b2467782a501a9074e30d861107710736565811905ca15a20e3cac919da11343ae402d805a39820c5c531031506a64c9861c832b3b841a2418d868e06320c8ce1b15a608c4122413987860c7208cc835057e28b418540fd95961a94516856b0fe60c3a06acd4f1ab22b3435787330ef102b610585d8811f0a1c2c84073958e0fbc056402d8a520732003c9f113de001c08c400981aa09b2003c5af08b1001609c81e70cb5000e00280090006232c003850b15b1001e56d8a990ec1001600181d315ae00240028ad9044d00160028ac903a62b5c0038ad902fe123c2548444800f0014564800303a62b5c0048ad312ee20e456c817f091e0644039839101fa2a6446c839b088a1e2c282849f094e12844a488b3000e00b456c40078746081c04380070662023a07ec26b15b101ce0e98ad7000600145648ad303222b640bf8597091e002441c8977158e03f454c88d908760f34222878b094222dc039876481fb03f456d4191859e214c1cf40fd8a162b62002c0fd0f8600140018a990a2a1c2456640fd95b214440028003159a002446c8a9914f22b1c07e805715b212a419581950ba606441fb864501261314285827b07461d54328419591b22a642f886e304f503f61988003001200145668a7d01fa2b4c46c8a9903a62b5c41c803104f617c432885b90e92022c1c785fe831b0b041a940fd8a162b6206ac5db0b6502760ba85db0319001656d850b15b1000e7858ad91d2e074c76d8ad700122b346a78a830a222d0430f850b1af6065456d8e59069e153438b87e50b760fe409b8327062e340c11184c3040a082c04e8ac919de03f42cf875302fe1e2c15284150df23bac2cb87130cae00140018707038e06a430684a90f12116c33a874b01a906a65698e1b107213ec1ac82f30a02152c1ef8e6109fa19b4368851d058207a415b82ab1e063bf410689cb03510d3e56c872b158d06a62b081a8813b2b6c2fe8745013a17944cf877086970d3c1a585168703147418e83211dd50c2676f830886cb386c56984fb0e7214ba04ec7c30752179404e417d95a238140be435383d23c0c15582b685333a2c14c434786a6146a1a2c3531de90c76327851a8613193c77a42f99cf63a42166ce790a050b1e73c8e908017002c278429f853e13c2162c00b09dd0b0679a8380856f3cd41a342a795322b6a147c345158d035606a8ace84ef16ac56d404f809e2b6207ec0fd159d089e20785ce82e7089c563416f82e605ba138c67d159d09ae2858ada846b09c4567418183ca060210ac5f3059907ae061841880c3018417941e584da0ada0e3cc651c22071c35641d383a62b620c6c18d0e05077e1ac8500839b2b4470281cc83a700242858adb0a2629843bd845a83532b4c4c18300832b2b6c53e846482fb383c2a58e60825317b43f2856e8137187c28583e8801300242888ad880df20bc4578234805b2b24247817f066a134432383cd0252151c57c81a88013187c01680090cba2b3201bc429095500b62858ad88013187c6bd83af159a01bc3e1802d0cfa2b6401b8ac5079a0cc40b38c790e46002456b875319da05d420a87130e0e175c76d8e971e160db472c8e6d0c4617f43a28d0318ca02ec0c482a50db2033c027850b0cae) (ReplayFast.packedGroup 6 0x7c56886c508be18ca045c3ef158a02c44688a990a1606241d68a7b08ba0bec13d8ad7091e000c0ab8409051605fc12886550b2a00a4039819d0a721a6405180770aa2025c061899f0116036c5688ad30c9219a44a68853086a024c1a2888908ae085413b405384a205fc568805302a218ea029cad106060c2a014cad7091e055c2c5859480332b5c247815704a20b5c00c805300aa00cc24380b7158e2b2c0d886bb00521fa415c422b848e0952057cac7015e012a10fcad115a60ba470d8e051cda1ad41cd836c835f06bc28680410965085e341809f09c908065298ada81cb183c3a380e483f7260c2c441eb83d62b6c267853f06c507e656d81290a7e1a0a0f5c4d7066a0d8a0f0cad713260c120e5c0031a7631e41dc858707fe13642cf84588393136435780bf0801011e1b185a5008e182a0d7c5850a19062656d8a7b08c504a60948ada83071c742c686d507f505ee350830e825329ec234408995b629ec4688a9904f5004e009851115b1004e5628ad900d6005c53d8013011204a4563825102a2021c565861f099e087c119845a82530944043850b0f06187c1a4833d04f6133c1d680770b29022600b8acb15921aec3f182fd002602ec067406b80262b6403580bb019d01ae00b8acb0fc6004c0358ad90a160b5c1d68a7b0a662b24094801715961f8c2998ac900d62b641d68089147e15c44c9807e8113005c5658ad90a1602242da861f0a420c62044c01715962b642858a7b011104a656382dd07e21e0c05884050692187c0c1827b00ff2b2456b848f02a6126c03f830681131f8c30f871908ba1d2c31b406b80d6142c56c406b8c3e005c5658623159229ec1f38ad702a611a417d801300d61b2c56c848f0936033c03f80b7016a0f3c21c406b8fc6090c0678ad8802707cc00940698a5629ec0bd8ad915922b5c0a983ad091e0c1c4cf89a100fe122c0cb849a8027004c03483ad15b22a6400b8acb00d62a6429587e30b0215bc33082930be2095c298812880d72b244c9815115ae2b14271808700da08ac0448594802701a454c801715961f8c00986cb047e010c29585f1057d004e03483ad15b22a6400b8acb0fc6004c53d850b048214ac035817b158a267c4d0806d0c9215bc1598ac882f714c4471827a80db095c128842880d70bec271845d0b862b5a034cac5153229ec3ba80171596021c034806b048e090403a406b802e2b2c0348087153229ec3ba806b0d762b241288151043e08cc1f9406b9532005c565852b00d2021c53d87750fc608d412b86e308c60bc434f849101fe11c410f4069953229ec0f983e308c614ac23488e111c60bc43af855f0921016e0368069043d005e001801715b1000e0018ac4802f2b142858017010e047454c805b14f6133c2548ac700ae0fdc0078ac90ba6191431c81c500d606241954017823a2a642f885f302f5003e00b8013001e09440a8817f043e08cc1f981c882f7250418c411d958a2b6408e80bb019d047608e8ad882532b5c2718074823b187c02d8ac700ae005c0098a7b09520b5c2888ac50a16189c1a4833f067609ec0c78ad70d3215bc2e987e300d5016e562805b05ae2b6202dc003010e12dc3f28a990bda01e453d84cf1a9e01dc77d807100ea0784268811d159205440bd821f00b606bc16d867f00da08cc0198ad11c0a12ac30084c906a217140e586a30b5e16d436f823b062e0eac6bd841f057a0f1c70e81291cda0db43088d3b19de185c0598559042e161c12986af09be16a437e810b053e13d4297839b1a062b240a8860f002e004c00788d11cb22b6437884a9065e39d413581c91db20aa418e8c790e421bd436685230a4a0a6418483af063e07a426582b6825308041f5829c823b1f9454c85ed00f201c403a8a7b0252047411f85df047607ec0fc868d089e2384471855b064a07ac35184d2864b14ec0da81850c962b442e385a100b20c92269c0ff0c49134654c860d1592090409444cf89c61dcc3ba44b78c3e2b6416b83cd0006021c3f28a7b019e0cc4288850b0176142428280790ade2b241eb81510c1a1224227877501ae0d8a255c003010e18343ba8077039e060203cc257048e12da038c07100f110a63308ac883b3005c00981d90e81035e06b821e86bb0f341ae407980f2087a1ffcc79158e34ec08786af07fe02fe30d80be85a32b2421481570a810b165688e0505d20b4214bcacf153204a20f2c26d0b0e141c69d84ab0549002e00582c5083a34ec05941a59592094401c81a50bcd03be01c80ee823f0db4736820b013a1054162827309f61d9c677827503ca1c1c35a82250b520a5c08f42d38d760b4a262cacf0e221782169c6cb05a512ce564848f09b9005656385c90d7a31ec00a8297852e12ae680800383e6000c56743e38a162b621d8c3af07c60ec2250c6f306a5127e03086d50e390d4e37e86e906a50e7e56c84a115a20b2c56b81f3159e000c5658acd0fc60e7c24f8ac889432b64566861f0a161972217c2c1085e07a630f81e8893f07cc56780031596187c29644998de612061c886e90de10ae602c82b8850700fc14141f38a222b620f1c1e303e511d62dd8a7d057511ce1e183ae85672b5c24781570dba165212dcd010e42096c06982b288c339b41b686ec85f313f423082f8806300c415f445998f233b4390878708b1116e56687f30c01)) (q (ReplayFast.packedGroup 6 0x7064cb81c0846707cc12741e9868207a200fcacd003e2b6a06ac0d5059d08ae08983a0845307cc296421d83e61d1210cc1f304c22b6a109c1f30c5908260d883e6840f120401641ff894208e20fec499005907c60f9862283db07cc021400b80162b320f5c3d1010e081a0f4c28b11e60d9a064c563019107160e281e883c3340c56580031a7608a20ecc39f1589071604682b680d301a456d41c383c22b6a009c01315b502160428ada8317062c56d406b80d62b6a0d8ca7b15b506be14b8ada835311d456d412f825e2b6a0c0c18115b502b60568ada8327064c56d407d80fa2b6a063c0c715b5066e1968ada831313ac56d41878c722b6a0bac1fd15b505be2608ada82d70c4c56d41658c822b6a0afc61315b5056e3008ada827b070c56d413b862a2b6a092c31115b5046e46e8ada822b238456d4113933e2b6a088c8d515b504264718ada81ff237c56d40fb91a62b6a07cc99315b503c652c8ada81cb298456d40db95222b6a061c9a115b5029e29382af05f21ca420d83091dd60e04190842e81470a8421d408f89c60f52025cacd158e16bc02584c2811b142c56c4079959a1f942da84c280af056c3f28ac707e202c402b811080eb2b2401e828280e72b1c56685af0aae130a036c83102d501a60c9867480bb00640078664800f2b1c196819b0fca2a44003404780ea011a029c053159101465628ac904a20aca026cacf0fc6010a025c12d0725005e566804d001e2b2402580170a1e0a5a00bc5eb009a012c00b8a7b0032003c5648a990fca0a5c13d8079017224fc47088e3079a021c2ad80f105421baa025c04d002e142c0018ac7080e003c56480190c3e174c058804b14f6022413d893f11c2238c1e680870ab60bf411587e301e22384471855b14f60a840f584cf05e20b84081803180b2071200bc06d0a220eec0018d3b001e33b430b80b318f605d43508d7b0e0e13e46a7858715922b1c2038019009a187c2b787e31a061c8420c84f70162174c0258ad700e609342858edb006239b400b850b001e2b245638019009a187c05885d3009601cc1f78ad70a0a29ec16586a9091a014446883d90a1211741d682fb00ba08641428409086e053c233846d08fd017656b819d02aa07fa00bce0509be017472c853701ca0f34271836d093e1d9c14386f50eca042c3428017051a1b3470d81f50de61e3c293852504d60a64034406d8c3e00640078ac90a2217f2034c31d061210ba02ecac90ade2b4442987dd0fce29ec4688435129a0b6422e897114aa2b9c0b788fe80630064026861f15ae29ec46c89770c06138c338803112ee236453d85990c620e3c02e403195a21aa441c80310b720c34328405d90721cc4018404d8a162b6a00ccacd003229ec2858ada808b091c03640198a1600644a2894108c62b6c2f885f3057d00662888ace801f003c2888ace801f142c56d8a99011e003c0d48acc801f2b14034839f15a212541de83d1007e0bd4022850b15b6003c565804d158e1fa456b801902ae09fc169815704a22a642f6857106ea138c2a8859300b901a62858adb153201a456b8ac5001e2b2c0268ac70bda02344d0899f014602ac42d81af030e19ec56640a395b60c5415f408d8a162b6c54c808f03122b32034c08f0a162b6c54c81a9159901160268ac7008a01a42da8acc80d3003c565804d158e1fa42f68ad300d2142c56d8a99011a01a40268ac7001e2b2c569856b0fd2109c09e408d811a2174288821c811b2b1c569856b12fa10cc25d8165021101a6569800f145a2b2a026c04d0a162b6a026c50b00d2013456b808915990136288850b1532023c0078acb159a1f8c53d84630a5601342b885f1057d01360078acb15321444566808f0a1629ec231852b08ba0bec0348089075a16542828509091e0eec5628045077a01342dc8756809b2a645668a7b08c60eb4565852b088a029c104806504a211742b687e3076e02c4049804d088210fc1bd404d8d4a030c13b85b50226045402c808d009a0bfc2f184210706108c0f681f0811b029c5668acb0fc62a6456980ad08f212d432482130ade0994046842280d3142c198808f159a2a6453d827b15ae117417d8463001e2b2c3f18ac5079a0fbc09d80830a22036c0ce80a30b0201a206dc48f001e2b2c56280b1008a024c08d80db04ae03e206dc3ad0fc62a642288271046a24f44a185f1022a1ae42af8059009a01940af408f811e01140928941001e2b2c470855f05fa1f8c566408f8a162b6a042c0ff02ae12fa010cad309460082022c00f1596142c0e18ada803f29ec397400f801e142c56d400f959a142c562801f14f62a641dd800f158a007c1e68a7b15320eec022808f15ae09ec042400f958e133c0018251010e0f3405880fb0a0a0d8c1c5838705c2054403b805b03b20f2400740a3810e09440c4845d04f60eb417d8ad70b2a01dc2e5408f84a205fc0ab848f011e151c0d64085927e24dc0228ac5003e0f3404383bb010a2a6453d84ce810b02141ae83630516027c12c808b092e1bec1df83c4811709440bf83d70e4901160f98296803f022c563801f0a220a5a00fc08b158e000c53d8a9911a2142c13d8ad702ae117417d8189075a2b14128817f0566007c0228ad108be2b4c16b84d0811729ec54c88d10a1609ec56b8189075a1174562825102fe022c2f685110bfa) (ReplayFast.packedGroup 6 0xcc40b38ac705ae1e7c05d861f0bf90116562808707b608d413e4041958a2b3402281b1010e0fcc11a8768806318bc5624019840e006c292834705360654046401186a608e2007cacd00222b2c00786bb04462b6400c85110099003e564800f15b100460088acc802f16a41124011958a010456c801715a6025c043801300622b5c1ee8ac5008e0164008801715a62b64009822300ae017200bcac5002e2b6202cc0af1589011e020857b035d00c60208ad900622b1c28881ae80632b1402081b1044609ec08481150ab60d240188ad1142a021c56c8235038205ac12c83ab0656174c0da82150a9e107c023804115b214440d74047808e2b1402c800309520fdc44782d50c8a02440c3818f00c60612023c01715a5010656c800f159100ee1358461027100c65628acd052a2b5c04483db0006021c0d8822304f60454084834915b208d407c81a304fa0a842ad823f02d606d41958047158a2b340d88223052a2b5c13d81150212000c1a4808915b208d40d1855b054205ac19580f9047e021c1ed80830ba6097c01d801315a61b3c56283db0106021c020803b02061b4c0184047958e06bc05c8593008d0a5e1d38239052e127a14cc767072e0a5e04b8e58852b2b1456c853d07761aa404b801715a50a4e13d8ad6851b0b3c06840a383b2028a0d4c1d9035106060ec818081e70764079400783b2001c56d417583b205d20b7c1d902dd01a60ec8068814f076405341f983b207e2061c1d90185026e0ec809a838707640e1411d83b2047456d401383b2004a094c1d9025102260ec8088810b0764042421783b2085a00fc1d9003d062e0ec818a80d7076403541b183b206c20d7c1d9035d074e0ec81d2844b0764112418d83b2063213dc1d904f504be0ec812e815b0764056419383b2064a0e6c1d9039a2b6a13bc1d904ed0a160ec83e8850707643068ada85030764194427f83b2119203ec1d900f9031e0ec80c684f307644c98ada833707640cd422b83b208aa0c4c1d90311061e0ec818684e30764339426583b21d0a10cc1d9043105ae0ec816a82cb07640b2415f83b2057a130c1d908d5056e0ec815a84bb07643bb423f83b208fa09ec1d90279096e0ec83d88277076409d425983b21b9a092c1d90249046e0ec811a822b076408a411383b2044a129c1d905bd04460ec81108213076408440ff83b203fa125c1d90cd503ee0ec80fa8403076410040f983b203e2078c1d901e1091e0ec866e8453076423140db83b2036a111c1d9054d08860ec845c843b1ac45624213849609020f7c2a90d2a14741a6808c81172b2429c808a83472b240bf8ac5010e00fc0d1803d06c104e6184813908e602320cac195075d00ae7368ad115a60ba470d8e050b5200ac06a81ee83e7381418d8391069e396404b81f483df19b40df409d8e4602cc3508559017e02720f1cced04da2b2415281e30006107456586af089a141a0f1cd3b044107662858ad883ab353c69d845903a9053605d858281432b5c2478763029a02820eacc79158e1b3405f8222837f3b6c56b830907020ec404640c9945a03220d4cacd036204dc0d441a79a9e1e120c0cacd0fca06020ccc0bb0e35054e30481de828b0d6434d81de823f2b243a98ad681e723cc47f845c81cb2b143488ad681ab2b4c0fa811908c1034676c866d051a02a67758ad71db20f0c123409b83e62b3c0018acb159a06c40a240338baa0ad2015ce1b04721bcc06a402395b208740018acb03b22b14011837f158e003c058872c80472b1401980b100062b2c30f81f3159e094c01980bb18ca084c22887bd0f8e095c5698a2d15b208746bd81d905d22b1470d8ac718f215ac3f4819b05ca14842b886ef079a14142848b41076a00bc072877b01360a3c054833115b2123c0688039087a008c015842d071618fa068cad9091e003c74b8e59066203cc068803f019a17fc1ee8e05191e0e1c1c5860f02a6047c24d861503a903ce30284ad034d02a63ac8482805f02d405b833115b22b5c24785a3082201fc242801d09b6008c0ce83dd04f20344215857e804700e4011849d0c5200bc0f1401d86622b5c2d182950eca16f401c801d00460534158849d01520a040f7857c80672b4c0018acb145a2b6430f81f3159e094c10e81d9158a0964563856b0fd20b9429082290dde0f34198844b060220d411986750332065c0b98249037e150c2ba83a507462b5c17d848f052a1d94079807f0066104212ccac515b21cb4007821c84a7142c56c421d83e62b3c0018acb15921f0c10e8ad9158a094c1098385054e2b1c058872c84a7142c56c421d80062b2c56481f3159e1aec129861f043909562018acc84a72b1c56c80bb158a1cb400c8ad8848339641b681de83e3000c0f88aca844333b4564826d054a0902057cac704ba02ba10dc5a50c79019e001865f1595018e10d806300ce08820fcc1b103f1052e564825102961932047c4e30b4a12e4024808e849f072c2d441c5843e0b3c1ef81c4848f14641234073958e2b343f280730bca0b9a0e2c5190389091e206808c8483161c20c41838dfa060c2d48e59012e386a0e2c40f0119011e023835e835319ac4c181a8811b071404682c0823f047c562408b81162b220d2c1a51589071e12d81c6847f06c417b423b86fa2b3203fc07f1589085e043821715b508d626b84cf15b5))) (q (q (ReplayFast.packedGroup 6 0x2d405b82430aba092400e86b880132b3c566800315961f8c0d88013159e003c566800315961f8c0d8861f047a09c413f811101f6157c0f68009002e02f411d81310bee04ac1b985f8802f2b14567800315962b340d8827101f61f8c088855f03da0024058817507a606245678acd00062b2c3f181b104e2044407d855f03da057c07080d901d2086413f809b000e0fcc352813d050a045c3bf8105095e289c2e082690765004e5638013022203ec2af861f047a019c11981310e9a1322009c1b10c3e09c2004cacd0fc606c433a862b0475001e56c8ac5159e003c0038ac701621cb2003cacf159a06c456c8013000e1aec0238ad3015a03240a080c30c3e1512003cacd15b2011c56283cd159a2b645698331000e112c05d861f0bf9001e5628acd00262b2c6bd81e118ca340c00487150e0e2b3c56c804f1a9e072c00180371a7605ec1b68e6d0532001c2da80170c3e17f42f48276800f2b145678acd15b22b2c0018d3b18ca340c0048d7b03c205ec6a78013009e072c01b836d0e2a1c1c736829915a606c400b8007158a2b340098acb000635ec0f08c651a06002438a87071a9e2b3c56c804f039600dc69d817b06da39b414c81b1002e009c30f80f2804f2b3c5698acd15b2013c3f281b1027e098c351805700b22b140098acb000635ec0f08c651a06002438a87071a9e2b3c56c804f039600dc69d817b06da39b414c801706ae3bac019800f1d2e01340ea8063158a386c6328d7b1a9e2b2c6818acf159a2b64009804f0396000c019803703c2002438a87071a7605ec1b68e6d053206c43f28263002e0d5c02681d50de633b41aa8389071a07741c7813f18f22b4c1e6811903e60b2c246802700da2b3c56c82cb0d4600c40b786750c3e12c2036c68505c206440aa8c8f01a6194c06f82bd00de12f42184027958a021c3b5802705c1018e14b82cf04d611840f74059958a2b340d88acf0fca098c56c8acb000634ec6328d03001235ec0f0817b1a9e004c02781cb006e0db438a87071cda0a640078331010e0f3474b8059158a2b341988087079a018c30f836904ca2b5a031cacd0d462b3c5698ad102de19d430f84b080b3396419182f30519001e56b800711e60982003cad7000e059202bcacd036220d4417807301da06ca003c057000d01365628003010e09440ab817f091e195423740179c361c9c5698eeb159e003c74b8e5905e60b3c026821d15a238141748016809b2b3c0078e9701a100de562804f15a6021c1e68acd0fca06c409b85bb07f2260c19880370176012c22386630ace06a40d9812500da07ec1c78058806f003c1e0836b006e187c115403793062b341fc85bb036204dc01b807301da0d8c1b38323009901661b1832305f6070a027cac5001e02c439640138c3e004a026c1b305f60a2c0e140379306092c56685bb036204dc3f2867501da012c15d4013958a2b3c5668ad9001e17f405d801305ae1e7a01acac5159a2b3c3f281b104f609741a4812f02520d8c33c821704ae086a009cac5159a06c456785fd0bd217940f8803b0026353c632820b001635ec702827315a234ec05980870176003c1e68ad91d2e2b4c70d82e909f600d433086791596340c0cb80090e2a0db4198872d09da1c1c0e586b5030616a41ca8037159a2b3c2fe85e50bd209da01bce5906c61bc41b5823104d6118415481bf027200dc76c4035959a06c456785fd0bd2179401d801304ee00d201dc4e30eea097456b4035958a0cc404383cd06c62b145678acd0bfa02ec0f88087001e0f3412b84b900be39642d2874f1c36353c632820b001635ec702827315a22b4c17484fb006634ec56c8e9707820d7c080809f18f208dc0ce804d0ed601dc02d870715ae3b640cf8161034e072412085a907be018a009c03b158a35ec1058acd03e234ec0598acf15b2016438a87071a9e161c27c80870bfa17942f480bb079a06c412b874f01ea00d42d2808d031609ec12e83490eea04a41af8363042e0bac02f86851c0e0674357852f0026022201dcac51af631941058acd03e234ec0598acf15b2016438a870709f2021c2fe800f033217942f480bb1d2e06c46a786610cf22b2c68181970d82078c02784f715ae3b640c582811cb239b41b680470e5a1d9c17981d507be0b3c016803a811b2b1456b820d09c6102c246814f05da017c0f54089958a386c5698087001e0f3474b81b1031609ec12e8e5906921dd417983c105120d7c1b182411db20bac17183df1c0e16a4031c6f1046219b409c836b08c101665628acf04da00246818ced0d76187c2624033958a2b34567818106da39b46a78c650416002c6bd8ad9008e008c69d87e5001e0f34198816718f20134383829106ca016472c87671d2e00cc10e8ed907be2b5c0438e1b15a606c426480fd0d4a340c0e582f3021619b409c846103fa075430f81990bf900ce5628acd159e06041b68e6d1a9e3194105800b1af62b6402380231a761f9400783cd0662059c63c804d0e0e0a441b280591cb21d9c70d8ad30362132403c8e9715a2381419982e90d6a018c5688acf159a2b640238ad303621f9426185af099201e434e89df0d46276c224803280c73bac0e686a5044a340c127405d9db2071202ccacf159a2b640d880790c3e08f42fe85e904a5015e2f480a2809b2b1404e8c64808f2b14567800f079a) (ReplayFast.packedGroup 6 0x21c11a83630fca39646bd800719de185c632826d082a1c543838d4f00160a44152801709ee34ec0128ac5159a0ea456c8197159e06c413d8349001e00241e680f90252085c0788201000208d40438e591af6001c677861718ca09b420a87150e0e353c0058291054a005c27b8ac904a234ec74b852101c62b2c23d859f003a2b145668acf0fca0004043800f079a2b640038ac904a206c409b81810b76051c018855501621f6c22a83f5025a03bc11b879c803b39b41b6816701060b443b38c7901163b641ef801d004500960978e6d06da059c041876718f2077437a801d158a0e9c24f82cf159e003c74b866d0552065c56681b104f60d241e680f90252085c11a8087000e2b24128801101162b2c1f980d108de00e4259401b8e221314021802d07822b4470281710c120db40bf82d103be0b3c0684019958e02c4396401395ae123c0ab84e300262b140038ac902ae0944567832f00822b2a009c765158a2b2412881a5004a065c3884011891e00aa002cac5159a2b3c3f281b104f60d240008009010e003c56c8007159214141e68e591af633bc30b8c6504da105438a87071a9e002c14882a5002e13dc69d8e9706da059c63c8033158a2b3c0078acd036209ec1a48ad900120f340b38c79000e33bc6328d4f054a000400b8d3b000a2b1456c8197159a2b3c0d8827b069200040048087001e001c5648505079a09440138489002202ec0738127078a13b412e803b03420fb40fc80d706dd00465628c65000e33bc1528001002e002472c8d4f1af62b3c0078acd036209ec1a48ad9079a059c63c8ac90b3e34ec37a801d032e009c30b826d082a1c54383808704a20b4476c836d0fca002c14884f71d2e00645628acd075200040038acf036209ec1a4800f00120f340438ad9032e2b2412882d11db2059c63c836d1cb235ec677861718ca09b420a87150e0e353c0058291054a005c27b8e970156030429080e301d603740088497092a38140a983df003605b4009833911d20ab4133855502f21a3a00dcac51af6001c677861704da105438a87071cb20a9400b8e050c122b242cf8acd159e06c413d800f079a34ec74b8d4f02d211f40f483890dfe0f8406282450722006c118866d031900660978e6d0ece0f7c01140059596071c3638005158a06c413d800f017619d407480cf09da057419b8606800b03e45628acd1af6001c677861704da105438a87071a9e002c14884f706da396456781b104f61f94364812f1cda1d9c0cb800f06920f340b38c79010e2b242828e9702521dd40fc820101e2085c041838b03ba00741d3849f059e19b41548029158a07745668c79159e001c564825119de003c74b8d7b0362353c19b83ed07d62b4c70d84f309aa05cc3798019000a03bc3428190805313b420b802905ae128c155802b090900ce38884c50086033c2768ad11c0a17a40938ad31c360bcc1f681530b520974174812903f21bc410b836b03ee1c141188e6d0dea007433681f505520062018c3c1066e0482016cac5159a06c45678327040a060413d811b01fe1f9404383cd000e2b241288711008617a4034803b159600d403b81ce80573b640114029958a39b4043800f079a396474b8e1b005a1bcc23084f30272006476c828903e9009e0d8827b06920042011c00f1d2e12547028609059e19b41c884610271007656286cd017e0952009c91702b1004656284a5010e0f345648251088a0f5c1d684170eea0dba004cacd04ca2b1456681b1159e096c003800115b20eb40048711158a2b2456b8157091e09441e6808709c60c1c0d280f700ee00a4024819c80132b140038ac900022b5c0ab8ad9091e3b6c56681b1159e096c1d68d7b19de185c632826d082a1c543838d4f00160a44152801709ee094469d800f1d2e065c01284cd088a381423b84df00120d6c143807f00a204cc342800d05922b1c63c818105de1b3418d801104260f7c01583f30dc900260038cef054a000400b8ad900123bac5628d4f000e33bc30b800b1af609b420a87150e0e0a44564825115ae065c2668e050a5e2b3c566800f091e06c412d83ad088a055c0128edb1a763a5c304814507be004c562800f15922b5c24783ad032e11140328251099a381456881570936009406181130a0a3b6c74b81110496057c2af8e6d01d62b2c0e981d1037612a425381b7049a0de40ed81228027131c01480510d0a0e7416483f3159611ec25486cd0722004a00bcd3b000e33bc1368ac91af6079c2cf810e802707d40534009800e2b2456b815715b2123c567811f08162b2c00486b908860c1a004cac515ae2b642058007159200040ab848f04a22b3c5668711079a0dc4043808e80032b645628023000e2b24567800f159a06c416b83cd00d6000405883f105ba1e0c30f840506920cfc13d8221079e2b5c17d848f01420d2c33b4001958a2b3c5668023001201ac00783cd000e000c56587e3159206c4009861f158a2b3c007802305ae00242848acd00d6001c0018acb0fc62b240d880170002058c00e81d9041100760678ad7017602dc121857f091e104c2b882490eda2b145648ad7091e0f34282807d0039005e5678acd158e06c400b812700f21d341d44017958a2b3c566800315961f8c011800f0abe1c3406740138c3e08a413d8221075a2b5c17d848f019e043428485050176)) (q (ReplayFast.packedGroup 5 0x2b3456980011a062b3c056813b0abe04f456c87e30c560bf2008cac515a634040038ac9159a2b3c56c817f1a062b5c08f848f02ae02b424d813d03ae06e40de8093001a2b1c1f78644801b28b456686a50fc615ac09d8226801300146bd800719de185c13684150e2a1c1c6a7800b052213dc0008ad9002600046808007159a2b64006861f158a2b3c00782d7000234040038ac902fe340c1f58c79000a35ec677861718ca09b420a87150e0e353c005829109ee000c1288acd0fc63a5c0048e5904820f34043811d0a0a0cc40678509029a1c3416786f7005e19b400f82d1055202a40498027013206ac244801102660e2c1c382750459004e5628007159234041288acd03620b5c00b8ac51a02001c564817f04a2340c567800f1d2e2b340d8800d158e187c004827b0a4209041a483cd010e004c16783eb05a203445628acd001e340408e83cd06920b5c68187e307821c3409786f7003e008415180930d01005e56b80e50c3e0cbc0048283067a1a2c2fd4013959a064c140400d958a2b3c00782d7159206c430f8283067a1e0a004c2d7159206c4141825a800b2b140008d01000e2b2456681b1000a386c02a800907a200fc29e807b15ae2b640a5861f030a09e41a1825b0089002656280051c3635ec0038cef0c2e09b420a87150e0e2b3c56680011a061f8c6808ac9001e06c470286091cb22b6416b80cf0c3e08f43858211075a04d439a815f0525001656280011a02000c69d8d7b000e33bc30b8c6504da105438a870715922b3c0078d4f159a1c9c03081ff1cb200146bd800719de185c13684150e2a1c1c3938ac900122b140038ac9159e000468080031af633bc30b8c6504da105438a870700c2396439381ff1a762b3468187e30362353c05d80b100962b1c63c8ad902fe00345628ac902fe09446b283990c220b1c37e85a91c0a00f403a83fd041e080a006c6cd0802324464786670cb2033402984b305d22b5c37e824704de16a4702808507f900262f082c4800b2b4c08e8005159206c456c87810585001670285a90dfa1e6c16380cb02661b3400687928003187c5628ad9000e2b240008acf159a00241e68013158a2b3c0078ad900322b145668acf036209ec1a480010012021c00783cd1cb235ec0038cef0c2e09b420a87150e0e353c0058291054a005c27b8ad91592094474b87e5000a006c5628acd159e06c413d8349001e00241e680f90252085c0008087046a0d8c56c8007159209440cb801d01760f042d280f7014a017c0ce838b07da01dc0a8805b00e205dc0d68095079500765628ad9159a2b3c0d8827b0692003c00483cd000a03e409482170002) (ReplayFast.packedGroup 4 0x2b642888ac5159e001c0008d0115b2003c6a78c65000634ec677868903ca00146bd8d03002a072463c80b107de13b2002cac5159e2b64007800d09da2b145668acf000e00046808ad900261294004801115a600146bd8cef0c2e09b420a87150e0e353c005829109ee2b240bf8d03001e3a5c0d8814d082e1b142228ed9092a087c16783df0cda04e407c823d1cb205f4230400d876a00040038d0115b200645678acd0002340c3f181b10d4a04ac0ad800915a628b40078d010026001c56480110ea63b6417483371af633bc30b8c6504da105438a87071c361c9c0028d4f00160a4427b8ad9000634ec74b83ed07ca0fbc5638c790ad6139c09d83011cda20d441782cd001a157c1ef81d70286114c32980c708022b1470d8ac902fe0ff424d8e050912124c2d482cf045e005a00ccac515922b4402980810e35005e33686cd01aa04e2009cac5000200240088d7b000e33bc30b826d082a1c543838ad3000a353c005829109ee34045648acd159e2b640bf82511a061f8c0078e9703623bac056869301f20f0c352815b02820ddc2b180190276066c006855f03ae05240838013002e006c19b8425018e0ff431a805c80372b3c0078ad9158a13b200ccac5159e003c56c8ac701621cb200bcac501761c3406d828e8027)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000000000040000100000000800000008a000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000000000040000100000000800000008a000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000000000040000100000000800000008a000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 85, 87, 91, 123, 156, 178, 231, 234] 0x4800000000000040000100000000800000008a000000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

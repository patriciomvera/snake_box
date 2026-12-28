import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1528f4)) (leaf 0x1da2b45288d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e851) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xc21742d855) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f636c6589b)) (.fork (leaf 0x13623445883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c69893)) (.fork (leaf 0x108175) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xda19416825)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15687c)) (leaf 0x1de2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x16e2cc53837)) (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xde1a433847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1548f8)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642b855) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x16625c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f22e45a839)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4c897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16a2cc51833)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6704e)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1538f6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d452895)) (.fork (leaf 0xe619c32863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12e25449883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346288d)) (.fork (leaf 0xee1d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822c4578ad)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1422644a889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15787e)) (leaf 0x1de2fc578a7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x16e2d459833)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5a034)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1bc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e43a839) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1558fa)) (leaf 0x17e2c45788f)) (.fork (leaf 0xc21642b819) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822c457831)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f460881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0x122814))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ca1a432845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1111b3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x108a0f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x79072)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1b23542c855)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17aeee2a4)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2e45a895)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a22c448889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da344668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1d432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1887092ac)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x1b21642b819) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b435863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43a869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x181efc2a8)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x16626c49883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1622bc54831)) (.fork (leaf 0xc21742681d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be36c6985b)) (.fork (leaf 0x15224444809) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762dc59893)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224447889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e6f52a6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xc21642b855) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea2d452895)) (.fork (leaf 0xce19431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625449883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x19a3144684d)) (.fork (leaf 0xf61d439853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e22c4578ad)) (.fork (leaf 0xba16c2681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x121892))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63746d89b)) (.fork (leaf 0x14624c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431825) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0xf21d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762d459893)) (.fork (leaf 0xbe16c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c63897)) (.fork (leaf 0x1021e434839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1857032aa)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21a432829) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe618c29833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1622bc48831)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20230440841)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d4598a5)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16224446889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a6ed2a4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2844e89b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a32c4684d)) (.fork (leaf 0x1021c434831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d84d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1be2844f897) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f22e45b899)) (.fork (leaf 0xea19422825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1422644b889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1568fc)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x16e29c4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc217c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1816fb2a8)) (leaf 0x1622bc5388f)) (.fork (leaf 0xb215c2a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625c49883) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13224444809) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b452825) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12223c46889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17def42a6)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xce19431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625449883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da3346284d)) (.fork (leaf 0xf61d439863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1622bc56891)) (.fork (leaf 0xfa1742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a324628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f81f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1722644a889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b61742d853) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca19431845) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xde19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d81b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021e434859) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x184f022aa)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21842c857) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c62865)) (.fork (leaf 0x16a2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc31833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c629c51883) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e22c457891)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f636c6989b)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf616c1d81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153876)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x202384688a1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a23346288d)) (.fork (leaf 0xee1d439863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15626c45883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822e45a839)) (.fork (leaf 0x1ca1d432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b22644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x188f0a2ac)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be3746d8cb)) (.fork (leaf 0x12622c41803) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e2d459893)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5602c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021e43a859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15587a)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21642b849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a62cc49883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xee1cc31833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16629451883) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca334648c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xde1a433863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19224444809) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16224447889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x73066)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x154878)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215c2a849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23646b859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17a2844e895) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d639471863)) (.fork (leaf 0x1a625449883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722d44c839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18c7112ae)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x18624c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea1b434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6604c)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce18c23827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x185703604)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235464859)) (.fork (leaf 0x2022043f879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e22c457831)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x85)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822e45b899)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102175) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021c437851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1822f45a89d)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd219c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7e52e8a5517090f761dc83bb04790f6e0f889d907b3282412143d796d6175c04e824687ab04d409b824087a32dac2ec80a1048d0f3e59485a6879b17642cf43cb8b3e0f261da83b30479093e5b5824f178e092a0f8cb7313aa07c44ec43c787560ea411e43c188da11ec1dec9b114990ec61c1838904810e96818904085df0bbc742439585de3a0a1c8c2ef1d010e361778e7e86f70bbc73e427384e636521b3c2731b250d861398d9086a309cc6c7434f84e63632166c2cd1b0d0d361668d8486830b346c1433d859a360219dc2cd1afd0b3e1678d68865b0b3c6b3432b859e3592194c2cf1ac50c9e1678d60864b002c6ac432385ae340a190c2d71a010c7e16b8cfe863b0b5c67e431b83163382168c2d119a10c661688cce85a70b4c66142db85a6330213cccb305b609e4652430985b63282183c0a308e6049a181c3b104790c0642387ab10190bfe12986a313761a6217cce991d360bc618c8b7085df39e40008e7a85cb35ac3d98d6c85c322cc45a88b71172090c4d389ab170900ce093803302590b7e66c8cdb05ab1ab45b442cf9aba09546af42cd9af635f40c4c7bd16d606245bb42af9ad62f0c6b642779b2e36640dac1b50fba2d9a139cd8904b2362a071c6eb01c62db2135cd491a8e2ef468e410f821e34ca005c00b1a8634cc137800b057e0b5c6a1826b19e6340c68a800b05ae062c6a1826b1a8a34a46958d1d1a22340416f8cf084df341c5dc8d0884d734cc6748bad19d5002e170827305ae341415f8cf705aa339c1688cd7059e09bc13b82af059a09ac005903f207a319a005c00b18e909ae1358c82859b0b3464642af855e326a13bc277195509be1378cba859f0b3c664427385ae0afc0c582d105a6346468d8d071a12340c6798cf519d2338c6688cc305ca09e41398ca3194a327c649818d19210b966598cad02250b8616b82bf031634b46978d1d05ba34546818cf505bf338466c8ba719b50b7668e8d07176a342216dc2db191e092464842db84e6324a16bccf904ae33ea15fc18b05aa33920c5c2d705b60afc13c8273196a32dc6578ca3194a327c649818b19210b6e1698cc485af0b4466942d585aa0b4c1678cc685ab0b4466a42d3997a000c65f42d19996094c66642cf84de0afc65c426f84ee09bc6544277855e09dc64c42af859a0abc64542cd859a0b3c81e903b18c90b3e0058c72859b09ac64042bf84de09e4653426f84ee09bc64b4277855e09dc64442af855e0afc81d903918c50afe0058c70855f09ac63f427984de09cc64a426f84ee09bc643427784ee09e481c903718c109e60058c6e84ef09ac63e427384de32141398277206a40cc62e4277801631aa139c26b18f109be1378273206e40d462f4273801631b2137cc7b04d72d8463b400b96ba31a2004c009181e002a133c009181a002a132c0091816002a131c0091812002a12ec00917fa002a003c00917ba002a002c005172a001a12cc0051726001a12bc0051722001a001c005171e001a000c001171a000a12ac0011716000a129c0011712000a124c001170e000a121cb6316be2e02120cb6116ba2dfa11fcb5f16c62df211ecb5d16c22dea11dcb53001508de5a6800a846b2d2c005420f9676002a106cb170015082658a800a840f2c4c0054203950e002a0ffca85001507d64b5800683e3259c00341ef92ca001a0f6c947000507ae4a0800283d324dc00541e7926a002a0f2c9330015077e3e7800683b31f3400341d78f92001a0e8c7c1000d073e3cf8002839b1e7400141c58f32000a0e1c6d3000d07063688006837f1b3c00341bb8d9a001a0dbc6cb000d06be34b800283571a5400141a38d16000a0d0c685000d067e3418006833b1a04003419b8cfe001a0ccc67d000d065e33d8006832b19e400341938cea001a0c8c673000d063e3238002831b1904001418b8c7e000a0bdc0070c7a00120bbc0070c7600120bac0070c7200120b9c0070c6e00120b5c0070c6a00120b2c0070c6600120b1c0030c6200020b0c0030c5e00020afc0030c5a00020aec0030c5600020adc0030c4e00020acc0090c4a002a0abc0090c46002a0a8c0090c42002a0a5c0090c3e002a0a0c0090c3a002a090c617001104662f78008822b17b400441118bd60022086c5e9001103f62f3800881f7179400440f58afe0022079c57d001103be2bd800881db120c00440eb89020022074c47f0011034e196800481870ca400240c1864a001205fc323000902f6190800481770c7c00240b98636001205bc2e1000102d616f800081670b7400040b185ae0022057c2d5001102b616880088157067400240a9832e0012053c1950009024e0c98004811f0644002408b82ca0002042c1630001020e0b080008103057c000407f82b2000203dc0c1000901e605f800480ef02f4002407581760012039c0b5000901c6059800480df02c4002406d80f60012035c0790009019603b800480ab01d4002404780e6001201ac071000900ce0368004806300d4000402f80660002016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2db2284c8e516d90cae4708b6c863f002430d42d38a12143c5c1426f96ce1f6c57d880a80a3095443882250f421eec5b5404f80a2013c5b7866316cd033619580cd1aa209ac6a38d491aa61dd46998d371a420b4c68380e31a11033631b831f1a6609bc31b80cd05a6348c685831d0b2e0b7c18c82db0b820c2464e8b9b193d09be68e8d2104de0b4a066cd07019a3422332c2bb053d19265b688e3187a239a0edc1db16cd191e1a2834b047919165bb85e116ee061c18d40db81be036c11e464391ea1aac39b4641948e313c526463f9b96213c6e6463d943228845c2463b95ca314456e45c18b8232c218fc31f1a7516762ce90048c7316748014637863e34f216fc2df19b9165e2cb8cec8c6b2dac05182c9048d18ce5b486a90c5d18c64cb8b6e8c5f2da445b88948c5b3f847f1857316ed18ae2b68561170518a6776838b1ddd189e12b86a9144a1b52312ce1f11763882311cb69116a1eac44c46219e7e282c7a040bf96de0d5405f83568c3f25fc1a38a488c3b217410e82430c33001412046179cbe0b1c72e46139c5a38bc70f8e211c262f64705460994362e12300c8a516d50d661ac8b6e8bf3247c47045f18dee23822f7c31709f517b65b7835d17320d622f5c0e10c160a7a2f4c18512322daa2f3cb71066611b42b545e5940e280c5c245df936e0f9e1f38b788bb70bcc28184ce8ba70bdc2da84ca8b9f25e42e6c6551329171e3f087e9047d0b1e4918b6d058d170e5b682a509c90a565b682a5052a13d6117822d04790e665b78197033e264a192c7f90ff608fa190c4f516ed0c6e2b8855685bb092432442d78fea1fb411f42cf96d2226461a8894859b1ea4448408b811602dc11e42bf937626e411f42af82562eac098427395e62a3c2bd418b9dda0e64777410f9496315c523400b855e170c13982cd05a235e416783210636002c0c582bf05ae35646a38d5b1a0e0b740878d091a921c0466d410f99c233d40878d071a8e33a4085410f9a0633c46808d171a52043c69f431b86363444192826b1a490c86192826b064234a46a0800b1ab5170e13b8da2855f36dc6da85c31b4a0abc6d345c385a235d41a68367065b09dc6d042d1865a170c18f8d4105a20c8469545c39aae0c7c69d8d331aaa35245df8d46863f0b446938d2505ba0b4e13c8d0c85a309e418d8d1284f30c7c2e185c705a20b4c2e082788b8f0b7c66f45c38b2e33ba2e0ccad00ca32ba2dfce6b000e39b22decea7000a3aa22dcceb512fe3ada2dbcf7308ea3dd22d2cfd70a263f622cecb79200216dc7ff459ba042099c8114323a052002481543218636345c1918597057e33ca18dc3210b360b7c18d459b8b2e33c213bcd9704ee2db43fe8d98848f091c5b5459799d2029467545959a8e35242c9c78f0f16090a2c8cb6f12ee299432989948b1f0c441a282e28b1716dc2d44589912e2da22c3c6d90ca219222c2c9d316e5160e4478b6883a320ec0e8883e8b0324943dd883a8aff387c71088d116d115f679f8f41082a288c5b94303875a0c0a2bdcadf187e2b9a2bcc5a516f115ae5b883b10482157e02d842681770ffc05d84048aaf0c5c278454f95162a3411f454b90122d9a2a3cb7108e615160308374836b06d43f38b6c8a7f1dbc121453d830a091a29dc5030a0a090229bc0cf01a208f229ac9a5135e090a294c00502320454197452796e6276462689da8a4b27545b9452195f62bfc17b83548a3f0f64200851d943e2894121451b87620df228bcb7709122de228acaf312e62b7a289c55715fa2dba274c50502de133a241cb6d0582069c1f744578b2216341494453862e2dc2130c4fb178a13d2034c39f090501960348b70807f04c4121800507a900f670f82611c4100ee35087328073024c120402992e208fa013c843182e2102012c03b16ce00f45b78039008e00fc0018025004e092401484e9025e2bec22b845300ca2da21bcc37916e114366e88de689fb253c4ed44ef92aa090a274c47316e1139e4ee8b728867122421944e5852a2db226ecfeb04c63fb226dcbd30529136615d8130882b3cfc20a8f4089af090c4aa89dc89ab2494494812a88a32ea4095406596de29943528450805300a45d58065004a109c5bb44c98fb62b8a25fcf111e4d12ee7bf825d1f01129e80584a689730b0409544b18932167a256cbf30b4d12ae4578b6a88f711ec80a44a788f6404a23ac47516e112964ba8994886716d42d441ed83da10ca228c69f08a108c65b5823116d222d445744938dae1a62241c5b50b45114e532845708a51206424884288ff21244268b8488fb3eec2838fbc88f7403c132901088f3299436e8a8312ea292a23bc7db16da23e448f86db168e2392232c6e30e6511765b682250525115e4818b68837f06fc0eb824288a71ccc612873083830704121445196ce2dbc22087a50f5608fc121897112962652220cb67100e30e44024433838a08fa1fec8f907f90a5e14b8b6c87b70f6c5b9429385262db2218c91f11c9109e5b8837d17ce0de2209cb4512ea2b821bec37d16e10a7614e8b6c8823168c5bc440d929e26521feca650dd21cca1fdc337066208f21fac4cb09a602ac281824087e7061c27843f184aa1e943f087a087df0a745eb829687d7104c207824087d312242d543e78bae167a1f1ca7714fa2e121f0c5db165e2daa1ecca0507b1) (ReplayFast.packedGroup 6 0x1ebc357479992a21a623cbc8f30fca23b23cacb730d521acc0e186888efb03543be4793862a1a2a219c43316f11e4634988ed044a246c5b5478996f217642cf8785845608a411e42018942127c11e41fd83fa0804120478381c211a421f478196de0bdc2aa83548eff16d42d5477d85720a940d3829e84c309845bb477b8ef6298422d8b728ef7299c5b742fb85f625745b747799e9a3d3c20a8f331e2a3c7a3bbcb7314b614923b4cb6d0fae23cc3314767934a0e2c5b745cb96ee14042e5867c8ecb2ddc2f0818509e10e367c78f6b07191d8e7a28f568e0f3c6c79a46f39e363cba377cef31e110be617c8edc8dd73b2476e45bf9d923b8a2dcc5bf0b711b7e7128e3a8daf3894720459d8b3a383a36acdf91c1d185e6fc8e14869f0d3c6f3427784ee370a2decdab1b850dee13b8dbc867b36ac6de43198632185c77a431985f216f476f42f985f20c6419e837b1d1d0be617c8eca86331b5418c86f31ca51b5630e86ef1c7918762d286eb1c4d16962ce86df1c2116762ce86d71bf516761a786d51bd10d3e19d834f1ba50cee13b833b1b7d09de19382771b5900de007800d049201841fd8036810f094c067808d0446021a2cdc855042a1872133c90504ce29b45858b23169d09e613c870685bf09e469b82df0b4a353a193c279064e166c69c44dd89ba1672380c4dd0e011be637c87008ec33ee47e4475f9f6e3f223accfb91f8d1d567db8fc68ea33e547d3474f9f2a3e923a5cf6307291d2679e8f528e873cec7a947419e7a3d4239fcf3b1ea11cee7888f288e533ba477f47279dd63bfa391ceeb1e011c861b08ed485df391c177471b9c920bba38bce1d1c611c5670d8e308e233874719470f9bde3812385cdf11c0d002e0058dde8e13002c6ee47079a6e0c9a13cc70704f2343a383cd0b1a450c8e80c832286cf405c191434da0324072196d017203903360668dc6861303346e2400b819a002c6e442d1861236ba066c707065a0d9c1a680cd05a235da383c3091b651c0e1848db08647406c191447ba01a11ea2cecffd0b391c067fd859c8c733fe431c46fb9fee18e226ecfd509b91be67e984dc8b833f442e045b79f9e17022cbcfcd0b2d0e567b8839487233dbc1c844bb9eda12ec2db8f78897712ec7c246179db616f617c8ec686c33a5c1b043519d2a0d421a0ce91068116e6746833c85f30dec2dc85bd1d160be474e45bd8b7a3aaa2dcc5b91d710bbe72d82ee86533964194431d9caa0c722dfce5106310dee379837b0b7e393c30b8e608b7f16fc73746f39c721bbe71186eb9c1a1b7e6fb86d79bca1b566e7834f9b760cee13b8da8864f353416f42778b4a09dc1a7833b1ade352c193427784ee366a2d2cd350b37342c68f42db993e0b6a1d2cc9d05b50c8e1d283230b36409a191c323205d0e961d285a50b3640922d2c3232059137626e8fe90b4a3f7a26ec4dd1fe517062e08fe70b4a3f722e0c4dd1fe1165e2cb8fe50b4a3f6a2cbc4dd1fdd0e561ca85b71ef90e5625d8f8887230e442db8f7a872312ec7c3438d871a16dc7bb438d89763e0a1b0c361071a0be4752438d8b7a3aca1b0c5b91d810d461a8836105f23a8a1b0c5bd1d610d462dc8ebe86830d041a882f91d410d462de8eae868316e475e433d867a0d0417c8e9e868316f4756433d8b723aea177c2ef067a185c734433d8b7e39da194c3950652185c73343298b7e39d218ec391063a185c732431d8b7e39ca18cc38d0632185c73143198b7e39c2184c30906c203346b98340861309dc6cf42df85be0d4419e83291ae10b7e13b8d9c85b70c742cb82df06320b6c18485c0807f1af405286b5007d0f2e5bc85d507951b4e5bc85d90795182679f8f410afa1822368cb6d0366170a2f8cb6d123e17c22f7cb770baa17ba2c7c0010b1d059e12a848d02da059a2d4c253018a0274043406996f20e7c2da806917ae16a22c3c06916f113ee124858688a72ddc588845309f51b3e12980a1010d0b8e00082eb09160b8a01dc6e10075124e129849284630894118430186022d9a1dbcb79076e0f32203c40517d2101a366c6fd10da0bfa365c4091756100a364ca49185a2942363cb691132307444b45a78d52095c4668a210da9168e5bc85a717ee168a362cb790b522f5c2d1445188a204ba361c5a716f1167e2cf8b788d8316a45bc44f189e22dda35fc8ad16d51ae64548b6a8d6722545b446af91262da2356c89916d11a964558b6a8d3b229c5b5469b901e2d9a1f2c3e516e51a6600089488d2f098c58c426584ca2cf230ac2670c291a564738b6c8d27238c5b6469184ae1b52347c9db16e51a364eb8b728d170004171468993b22dca343c99d16dd1a164cd8b6e890b09540b343ed87da2dca12ec25d09091a0e12c87d28d03094c043435586aa2dba33fc249006d0d4e1a98b6e865f001419744f389e62dda33ec4fb16ed13e627c8b7689ef13dc5bb41e383c62d9a0eec1dd16cd01f6001807c83c307845b3467b84aa1e82125c24b16d50b6600382d8849b09345b5437786ee2dc21aec35d16dd0d6e1ad8b6e86af0d5c5b7467990162d9a33bc80d16cd19d64038b668ce726545b7467184ce2d3a333c99916dd0dfe1bf8b7086eb0dd45b8400980122d52331c8e916d918de4488b688b4316845bc429985322db214dc29b16d90fbe1f78b6c8c37094c34c450f91d6))) (q (q (ReplayFast.packedGroup 6 0x206417c459d85ca0b6c2ce45a585ca0b6c2d2431985b60b9440c83191e110dee16d82e506f5187616d82e50c3a38ea1a7c2e505b60d3a19dc2e505b60cea193c2e505b60c9a135c2e505b609aa387c00b0e1d1c2e005870a8df30e9437c44dd874a1372380c3a50e0117061d285c08b6f0e942db474f8c5a1d422ffc62d0e9d0e464968390872b24b47b283948acb18b47c8446f8c5a3e4a17ec6e10dca08fa17dc2fb05fa2dca165c5dd0aca11bc16585ff063d25860c2848492bf0c541ff495d91ea251a4abc1db00aa07820dec1b9037a08f22fcc5f916d91b6636c87f50f7925460e381c9047925363098df31bf9252e5758af11709232e46788cb0485252623a8a7f16e20c5c1ff4947923e1fc447649458d1a312434448e1819604b2210ca5f11c110665b780430f410cfe20c842117050ce619c833f0479250e5b681ad0b851dd66a487751a8d0b7e5b98f17082a0b7a4a0cfc51f563eba49fc9030ce915d67dd85751f7924f65b682bb01920a6249dc2db05ca0cec31f850c9273297c3738a48926f0e141c38b828cd30ec4186837e8c9b19a432682dc926b3b645b88efb1dfa24ce3148ee112633b0c766492f9dee3be43148ec30dd522be1d28fb5115e1d8438085b7125711ec37d84a7125521a634e8c430c0120a64348b688fbb2bec414470995e62b9a005c2e50e1224bc6dc88710fba002a497c309001521c61028da48c5b3e2c2518f8c85cb35ac6b6862d05ca2da2316c17116cd0e963168b7085b721c416d865f074921c65b3887105b619841d2487196de0e9402982da903320645b98870925b3da422d8f669257407c19147dd85a20332378c7dd16e51ade37886b70c3521de5b680c9058221da2e7c0c90362239a0f7cb6f0caa173c0f78630925306cc491c5670a711bd637a866f0f69247631f8da6922f2ddc18b856709e124560d88772921f2dcc3548057944a1612012c057004a19fa18dc31b16ed24365bc85d5086515d655f8abd048515a62ba856915c1205e5b680c9102d241e11f82d712031bd433782dc91fb0c3c20786ca80a308fc3d482d716d208fc2a7805091df112421f41a38346063411f40d781ae035452448eb862e119c20448e98de21bd411f484f96e6213c5b7426f96ce212c3ed826e91cf01843b9c0410cfd1cd660c87348ee31dc43b98b8491cb2dbc4d18aed0d0d238e5b982fb11c31aac29248df9836139a2c4c58918321e6a249c6b709251e6e5b488b50f3516265b488b50f5e1622220cb67160a1ec422048dd96de2bf431848d785da232246ac63103de19ca468c6610cba19fc466c1b116cd1a6e5b387db0d35075e31b81d70d651ffe5b489030ffd2326189868a88b7232453a845b16dd23265398b728337067c0cd8730812b025404448c58b5a16aa460cf0d104b3c9479b8824907b20f434348bf871e090234dcb67108e1eac1808c150d3522f642382429167095411f48af9f863f1423e8fa91f5d22b67d78fbe91572da445b86a904f10b7e78f8f331e9109e65b486af18621aca135c27904d60b7a11ac2a5046a2da2454cef7114f3b3477042059b9608146e648a59e7e10947a048a38bc20c5c1ff8bfb081522665bb832117ce13e20d0c65b0342199a44bcf9d1f5d2256413867891270cb41b348919b9621746e6488f9bea37f20eccb6b0f72210c0ec84aa910f2ddc776818b06be14ec33e451d96d61ee435f81d91085077602081dc83873cfc28e8f40836f070c0db86888377139c0dd8524910b0acc162850091030aac1528b6715f60c0243ec349068608f2111c221044608f243dc2b3052d21e63d2823e90ef2db415281a7052d20e65b488b5107121d66e588551b9921ce5bb8fab08fa1d547d98fc3103921c674382fd1d11206674382fb1d1114062808818904b1d243bc874b1ebe1d3c1c88824906b22cc41a484f92aa1a1c0fa84e6907b305434242358f622d9a0f4c1e9046a2e1241ccb6905560a942c487ab16cd15be1ea813285870b0c2b7831e906f0b04093483591722e12419cf371e990226044868090633d347af445d85761172417c0f3170520b633a81990ced20ae5778af9170920a62e38ade84df09bc413cc310a9520963aa8f93103a208e7d088219f663f0a40ec6f90b6e11ec37d832d094e0d9a40bc81716d9206627f8b82902f0a94241480f844a2dac3f38c230f91203645b8242901722dc348480985862e0a403c349068613d2402c7d50fb208fa401cdfd1c25199e5b7865b15f618c462486668fff1eac31b47c396de196431887c3033e306439c47fd8d3e186a3fdcb6d05262f2c14c47f98cb618c40d0c1a10a951fbe57d8ae08c9f193c16e47e796d61ee445a86be8fc72dbc579895b0fc319cc0cd868689af2dcc1ed83d90d52135a3efc6590ede1ce23eec3d90486255434747c9844a1f245b547d396e6256c59285248fa329bc32e87cf8d56240c39947cd8fb61fdc2e18b668f972db415182b107dd1f263dc82308f8f2dcc12183d90d521a3a0f1c8f903c51f165b585e1030e18d22ddcb290b762dca3e1c19f03361cd23e0c59f0bb22daa3bec2250ef90836103820d15c11efe47981e38fae23b20eecb6703ba2f040f147bd8ca60b723dbc469019610fa3dac65505b9128e5bc84a316ed1e9e2ea8b768f430d5c5f0835a8f3f2dcc3518b250f3b2dcc4ad87768f37) (ReplayFast.packedGroup 6 0x2ade2aa8b6687e715c41f94ab5814611a41ff4ab3836200da558cb79141a2da4557c5bb0b6a10823a7ce4d1216392a066c74f019a2ab46e040cd819a3762556cdcb1b9a2f446dc4aab9e0a3c0c1d189bd16e52aa648186368f7b1b943de42ff8dc60bfa553c91901c22db20e6c1ab039a08fa550c7f114012a7e21f844f088a2e0a526cc5314990fce5bb85d707e521be4378b688c371a8430d4a9d8026003c5bb82010bae06141904a9995ce30ec56e44f396ee0c6c2b8831717fe13ca54bc4f5145a1212549cda70b7a2d9c6ea8dd7040a36e419e44db96da136c14b4a6196e6298434449c9857e2722548c39f142227245b9445d88ba2db2547c1d704852a267a48f4b0c423cac37947ad96ce211c3d6867692b325643b0471782ba1c5a536c44b17051c5e2e384fa85372db42728bb705351c4638b87111c3e388470b8e0b17b2382252bca2d0b6a1b124d6c22512792066284860d16f117fe23a83ff06222dc2237ceed1dde18a44d68b6e80ab133c0f081db00aa14ea1cac39508dd0d061ca85fe863b0c741a042db85b637623a7c0cd1bb511be237874e86c311bc7d1435186a220641b08ed694ab0d447694a4786a23b421c8cf61072103960728a4690af10545b981c310b6215c3044a1396ee15ce2b98b709217242c5b4479190de1f944798790936f153c52b495d802a2952473c1611425235e36d895c901f089c40747958f2a2da2412ca6f14d91ab63568b688deb2db448f882485571f6437a4235854a0aac11a8676919b031c47347cd96ee2dc418b857309e116262c48b688917122c46b47c191ea2db44858903119a0a5a3bec7f10f991b66305877c8b1f2de443788630f8106a64bc86d880bf017c0d442e9893e0ba2248c66f136d0e76248839d05da163a4e6c9cd16d925164a28b72922b034448a47a18f422dba2dec2e50b792a1e163891b07dd2a1652f86dd14992a0e04b812c939f219c4e74a37946e2daa53dc2c7057621a64348b6a94eb25f44bd823e825304bc5db812894e72bec46a4a7192b62bcc339405180a22da224ec22f16f103d607a8b828937126c24e823c94db1aac535c95b164a277a533c49916ed298e4ad8b6e94b33d7c1c8406380c619fa52bc23f05ae1eec4328a3894ab0804464454d8a9a13fc2694a4781ce08f2520c65d0cbe0d5233acb670ca219d251cc7a90cf51b6633786d8926f24dc1ae4a378576093a51acb230ce11ab63d188b50d5928ce306860b09f128b624a8497047905565b481550c6d273e35189ce945711b421f43bd94be0ef2514c0d901ba08f2513c12d173e04ba511c54f0af51c0e38185fe8353031c0d48772872f1d8c1cb8b82869f0cec1a7850d040a36e24ecca5f149904c60968ba1026115967a484bb8aca3d6c25d461f866a276430f4a2180ce12e245ec84b117928666a48d470285283e5088a4914be283a418cf3710620e4250ac47d16ed0e5e77683971ddd284e2a789530d311d8e7778eed07262dc21cbc39716e10e363b1838c942326f41cf8b72941f0e7c5b94981930200a64bb8028941b2de42d08bf50d8518363068b4916d928065b6832b184e198a352c6a5186e1ae22ddc5bb16d127fe5bb850502fe22623fec9d3047e25ec52346bb90ce1aec3fe46ed8dda34241358d330eea032468e832693f30aec09649f58dc61a7c43389ce8b0706b40d8823c82ab310c2c1414f8a02053c0aa853a93c3030c12049dd96d6382431289db9c2638a249fcb670cba24fa411c5b708de208a439cfb310e525be376896e93b3296c5b744f994a230a4523442188422dca05ec4f1017a13e24ebc8470f72210a4eacb0d161e17924e9c9bf138208fa4e8c97b137e29224e7c9c10d76186a174c3a905d20cc446442d3827204ec16983d48c2738bc3098e091c25273614d8bb30525272e11e85370cfd272652f8a48936f1f6427d47b396d6178429e443188622db210dce1f1196388210bc21704362e0a0b8c1710f662d9a4dac09f0d0126ce06280c7047926be22a8b82935311bc7d049a7862e1b2a4d2c0a3080526760c2889893371a9c12146fd8dfe1bf411f4957824e2ec40944403880a2f94201403983c2255c01c499987622dc24cbc05b08a126561d88358932723d43558732932303a45c1498f830613c24c3ca1f048513f65b98a5b09f902ae5bb8179090a02ac19049818dd225be5328a488f3325c43cc496d858e24645b580a3048d25ae16386be87fb19741fe406f825601bc093496991de00cc05d824092cf04b4228809700b614ea414c6870fc220a24b2cb6f12b62bcc34387e3105307d412142279052089c5b548ef826a026409643cd96f208941e6439b8736035423388ee842b372c6e68215043a09023b6c47301460ffa29fc76d0a7d258e5328a4a92830624190492d827204ec5c148df81a6090233acb670f622bd433a48c1923e1efa214c77b08ea10a452848739f8616dc37d44318dee10c240ec25904851d865b988df0d190e961d28fb50ec2250440e48258db6143a316c3a5125a18b477e8f0f1dee23023a8c3a5125a18b4412474b874a21ca390c3a510391c0e496874a871b18b4496838c8b2f0e942cb44bb925a12ea172c2e50e0516e640c85b8868320641a0435190320d42184c8190e410b6e172830885a30b94168427785b60b9413b40cd85ca033217cc2db05ca)) (q (ReplayFast.packedGroup 6 0x302e2dd8b590b4205b41ee4a5394b625d45294b2396462c745c245f9923e17e46228508981318a47614c07983a135a13cc6eb0ddd06de5b486a9036e09e2600c86510ce08fa5ffcb6f089a0d523ffc84f04850e6670f83991c411e565b489030ffe1e541214acb95962daa5fec1f104851ede1d7844d0f6d19ee3dd867a8f5b2d9c3ed8af50f590ad626984cf0b760ad25fdcb6d17eb2ca458f458592b616125f8cb43123223b25f1cbe316d12a461d78a9097d324b41574be3964a195e3d881548a632d9c42586570a9514be11382250d2514ae4db8b688a472dc4298852d0a5614bc291892316ed2f7e374845c97bb065c39b4bdb8daa1b7a166cb25059922a676c8b7116de3b1431488a894731fb43dd8a3897b32de42ea879317ab13d42cf4bd394be1cca3e9c6ab0fa52f463818754925f2294120885d9e7e107c7a046a79db22dc47678ee1125d015e353805690ab215442e8242833b29d453f8a528333387c714419383261ce40c88199107d064e0c9819d107d23162e488c4979b064c420469790b61a5a5e5cf3f08363d025e4c6e7178b194c3994bc3847e253c5584bbf916e22d437846bb8dc61aea5decb250b112eee4f98b5c8927219c2494bb98b760f3c26f84d2976f254c210487b96da0a8443d4bb596f216b42e286c08cff2dbc022867f06d20d625d8c4151e291bee37d84a6975f2cec6298bac81eb0d541ac80eb01e92eb652f89b116952d8e2d685b117052d662dd8b2509952d2e36e8a7f149d2cee4d88a7f15092aae5ac8b4a8e972d8c1b0874a869f2d6459d834e874b2d8c1d248af96c622ba316caab16c618b249dcb59167624ea3a8cb630ea12eae5b1874a8e432d8c39046ef95561bba39dcaab0e7512fe55584be84ef2cec13b42f996762d6417c459d96762d642ce45a596762d642d2437b96760dea30ecb3b16b2187219dcb3b067509ae59d826a8a1b2d64286470f96b21c3a005cb59001637bc703447b96c611ea253cb63094d2ea65558f0c974f2d646f64ba596b237aa574caab1e1d1f4e53787d2859f0b3c5744ba38b6a2e7e1d38b9b89a6137c3604b9996f21b045ea85a0972f1b6c29f873c972b075c1ed4b938b7618da5c8c36908a12d7e0f88b5e837f07c40df493794da24da5c7c227044a19225c6c04506a9203645a880c9717297c5a186e914912e260228036962b05b424240df808a037c01b4ae98d661b1c2dd8ae892db2c5441d42b582e218da09fc2b5027e2a0a417cb430dd223b207dc4cf105e132c07d84ce86332d645558b3b1db20c62495cb630e0224aa2f4c5e912d9001e0038b82970f1b5436bc6d706392df65b3804d16f92e065948b6896ff11d453f840096fb2d9c0b6855503b51e5e48d88630f2d2dee1d887a088e311c418f4b758cb6090a0b4c17902d212125b2cb6f0aaa0d4a5b1cb77200e178c804470b96b237b438548bb9c32184a29ac53516e2159c1a3831708ce0dfa1ccc8bb04be2daa0cfcb6f0732067c6288684837f22243218733032e06fa5b0c65110f12d7e31b81bf0d652d765b989b114be1a225adcb7312aa2cd25accde1044e378a4a6cb6b1c16385c4a64b5796f216d41d385a096ab2de41d785d9165d2d4e77687671ddd2cbe5bc8b2f0b3d2d464d48fb2969f2de42ec858687bf0f7c27344c995f613225a6ca5f13bd197e36f85b880a7197c0298b66810f02841d080868d9f08f429b83c90d9d2d2e59d863f16ce085450c834e9693387c12d8e20968f097c6f98e211bfa276a59ecb6d057603843fd4699847e274c34c46358bb218d2085cb3b022e042c6998d4706750c9e1938b3b9a0e3424071486f9bfe384c45f4227844e21bc5b64b39857e1b22565c0a315952cde5238ee4966b2dcc53786ab0b092cce4b98979047d2cc605083fe965f30042bc4b2990d621b411f477596e6161462b868c864f0c9c13587751a6525de5b98a5b09cd0aae4bb82aa964f2b946298ae2931f2ddc1008317131d011e023806b06b129b62218a6c880f02642034093883e287c0494b21862e17843b64b1f96da23d43244b1b81462c5a58cc31d1c5238fa203c425080d2c565838b14962f0ffc5f88400962b14ec4a048fd87d623f4202809904812a3e0b881da87db297c58a43e58c5e2a3a03ac3e500ea0fb258ac6ab13bd1d3e0c28166863b1d3c18e45b98e9e16e2194c74f06511c6e3a7871a85df1d3c17742f98e9e0be218cc74f06312c4e2da848909a5207627a8b7883c31ecc1108b6a81272074120408f8126023c0f04b1196ee0c5c2f780a909e116ce2d9861496170f242084b09814627e21d1c3a3137a2dca583c40900e60ffa581ca6f0cba1cca580cee7126920de033883695ff1b6c47a88ec94732a3451c4afd8c423caa447ce2d0c261894447496b80ce0aba26dc29709b625aa578c8a50386000c29d48cb91962da228ecb6b03b2308c28e4aeb8f7612aa430cdcb10c2373245fce2b1be61b520c5ceed1dde062c45f4ae982e2132a56dc90b053505c60b88b6895b305cc0bb86f09337266c5b94ad196d60aec12580a7048d2816054867c9337266c1ed495996e628144ac4acb8576091a26ccb6b012e0aec26c8ac180ee092a55fc09702612af600b80110791211e77685351ddd1a0e3d588b5108e1a0a55dcb710ae2019c1ba49af88be26ba1f9c3f316ed2ae6509852315c9) (ReplayFast.packedGroup 6 0x2ba4385871105de0d445b786290e4e1cec6588bdb1dce1aac18b8f551f5617547958fcb1fea2a946d382d1019a1c2c5d38e010e2238dc1778e171c5a390c19483511d8a291c5b786290e4e3b345808ae90e76297c18b8f550baa2db47958b671f961b744548a4f175211d47928f370e921de452c83950e9612ec5d88c930b721b7c36a8aab0aa6317c618822d18c52a9669984730aa6317c5558c63090a1b5411684e30dbe0f3c14d859f1f7616e4485839f0b7e0554210862d15492f6e6d382d1019a1c2c5d38df31c021c4471b82ef16d22dac3128e091c2e38b4721832906a23b145238b6f0c521c9c68e832715262e946fe89dd1c7e0c747668b0115d21cec7fa8b6b0c4a369c16880cd174e38047048e171c5a390c1948ec5148e34741938a93174a37f44ee8e3f063a3b345808ae911522ea47928f2b1e6e1d243bc8f5514b20e5462986ab1f563f2c3a58c890976312c5d88493192634cc2dc8aab17b532c652f831716de17543068bd708e632c43068b6f1eaa3eac7e588a91752219c7fa8c88996324e452486e30aaa154c62f8c6304aa08fc4ef8ae582ce05b427184ce93bf297c3558b2512a610844ef839f15c9219e4bf847317ae297c35583170baa2c94625825310ce0bfc0528553162e257c20086890156109420f856a99133e6423e8c2698cf2ddc2444c4b92fa25ec4db455996de013422f855910e52f064aa8a1f12ed0e962c1829a85f33e646d382d1019a1c2c5d38e010e220bbc70b8e2d1c860ca41a88a551dca1c8c77d8ae90e763c8c79b87490e0634741358b671b720cf455586d50dbe16e47678ee11dee2ea478f87791e6629644d483a51f3a12ec5d88f490dde229442e86eb042a3b0c17c85551a92351c2748149125d2e260af8c4a956b2da43558a5f02aa1c3452444d389a62f042664ab38d56175455987d28d471a8c52d85d50f3e2ace535839f17f2269a242c48507660cc4345448596d21aac2ea8b6d0b06154c63184f5090a0f3c14d817118cd26965b680c9009a2acc631822d1285154e06e8b88889f1aa4512894486e316ec2da85248223154c2d8844f055a185207dc139027632241ea40ef88ce17641d780cb01462ad44d280bb06e2114409c813b07aa05bc07d80ef125a2d8c08884cc995f1ba46554cad900e31ec64a4c418b7616d45af469598821a52655c8f518de3106620850e99532de41d78b2e89b7136c48586b2913b22740c9880c84b309640c54ca78c4a382a64ccc990b712b965fc840892972db44e683ef01a213d2366c6cd12962b92652c90b09c91e265b7855516f21ba452f852f193a2cba045cb79075e2d543c4822b0115328e5bc82250c162cba647c1ad0362323c2c14045808a0d62552caa51f3132367058e29117e323410d4c319a662b6c618425f8b721b7c12dce1f1c42086c12f825b0c31328670f8e2104be096c1d84c9f86c23eca608c4670666304264ecb6f087210bc5ff835500a61cca64dc5b9185a326662186de992f20d43574c95845e08b427a8a2d191d319e4858154816b0aec2ec80b5060e01841b883c90ed914ae37186e70a552aae68e8da718ce14340028aaa99273b145b78b711db218a413c4c9191fe0b3a647c3c917393236448850c98631b746188a4e99172da443386e307ca2f765ee8732991305bc07d4c87864e205c68e4c8596da14dc2e14c8396da03542e14c819dc2313263fca5b12ea2922624c4691891106e79f8f410836108c5c14c7d864e233468e415382a6053a63dc3490b9d024e2dd8093128931e64a0883a98ef0b5c31d4c7588d213aa639c1b1035a0c0c634858298e3390c1944c6f90c623d434a4c6d884a024a275c5d509d6317c1004bff96de01345ff4ae5864a153c572495f8baa08f41e4895e93c32c1c036c06d13c1316e6ea8ba490e721cc1aa4add95c2316c56e4c6b8a9e0b5c5724c6986721e4a633cd1d1b4e2d9c286834f10ea1652632c1ad0e9d318e1fd8c4e98c32db452480e305760fba62fc3b51891317604c8425080119fe073867e98a3166c6e64b31876a2cc235bc6a30d6d313e1e4895d0479313677b8ba890e70d7c1a9440380e201ec20144a78c1a3cac1cf8f151fea3c8c37c8f3708f63d341a68a59064626a443984a68cff2dbc19b867e809f013c026867298971b8c4e446b790ce1ada10bcf3f1e8224bc211841b042d312604f83fe821734740854c478a1a37fa621c50d0da9224e2898ae08c733cfc7a088a50125165e44985970c72129a61ececf1dc1024e512809298771b5432f4c399e6630d677b8ba91e3d0e3e776838f1ddd30ce3538ba898631d3439b40b58bb228a405183b3173a02d41ff4c2d9b96373410a825710a930ae7958e17111e390c1948a471c2638a43938ee51c7e3bec18e8ae91d9a1cec770862c954324645504c29858e064a495c9a91fea24aa613cf2b1e4a3052610ce3f06390cbe12083b1065d307e2868dff1c25237e2048b0711bd306e18883fe982f028c5684c159e6e1d243bc870314b21d544d4892b9f663f0c2db892a86b70d6c5b74b9d86221a2a178c2f111cd24de5b78333126d208658383b086bb22a45d4435b86ba2e741ad47218eaa26a4410872097633c847998a8917623d22513c099144d1b1e3d586c6982724b40984037808600da608c3af089a035421f4c0f8146255a606c2790de5)))) (q (q (ReplayFast.packedGroup 6 0xebc2448b690126163c2f9860b0c1a0484435886d1666218c5b58b6714261fc456e80ef0fe2311421840ef81de2dc2049c0b516ee0ebc24485d506c2167c5b88b67016a01540498361022207640198b7709122da42b680ef195a2dac48c8cae86c300cc05a81d900aa024c5bb8b710c161fc430685f3024212245b380ef16d6246450041d996ee07642b88b70800f2f2c003860883b32da45bb8033016a1d441b084070d56122450981d9075e17546518b430be107661d785d5123e2da436084330b7625140ec8b7089c32a4c5d241d9862e119c47583ff089e287c05281d90486000c336896c880f1fc40194361816a18341b0860b0be10d863f8803284db3be45d440df9f3a0d8445740938ea200cc5a18a1312ea1fc456e405596f22da45bb8033016a1d443518a6f11ea1aac2ea8055044e21ac2c385a30b7614944a78b2905fa2f1202ac0b516ee01541d78b2116e10156019875116ee02d40498b6b09c2179c23483af0baa2da43518a6f11ea1aac305806901be1b142cf897512aa16ec13682850c6e25141f28171080e19640cd88dd00a9179e5a18b6b154200ca270cb770baa2da401980b50ea21a8c53788f50d561384113886b0b0e168c2dd8525129e263417e873289c32ddc01980b50ea2024c5b486a316ce155427488f50d560ad428184e1075e17542348b070bcd1e0e36d891b18dd024e5b480930fa62de41cf85d511d62dc23a8c03316862de45b38b6916ee00cc05a83af0baa1aac47a87510f121d445b480330f062daa3c9c6db0bf11e0e43188f5123220ba3a8c7f100651c2e3058c108ddb26a45d540b5816a2da433280328dbf140417846a389122de2332cb430dd22e2c4be897b17e902d605a8b708b57160c33240b596ee16ac0198b69171625fc4be897b16f22ca411287f10bc22d0c47a847311ae20bc2f480b48b5700cc5b4858d16d5165e5b382a5035a2df22c6c86311ea1ba4275c7f117e113766538e28806700cc5bc448593c2102220ecd3304d5105e6e58dcd042a086420b841d0c55112e18b882088870c9c43b8d1c81fb12ec7e18f9d0b6e3ebc26e8fbf08f6165a06fc6c500d216ec292403396ce2ddc0198b71075e175418b85610ada119c4758b0701be2da4049848908ce2db430583af0baa167c403822d045e32543c980e50b06009421f853b01d2134c5b1887a81bf0ebc2ea88eb062e2db43058b6f0666038462487830896110c07e85d5075e0c5c624849f18ea160c06f40fd8f2631cc43d85530c5613d407e85aa85e32d8c26940938fa62fe4412403385e22db4049822516ee17545b48b6714262dc418b8033057611cc5908c5f0ff60ecc51485830e9d00ce18b897514b6175430684890d4631fc3648a5101c611d405182bb164210044fc80330b1a01e429d84d285e30bc45b78b6d012608945bb85d516ce2dc418b80a3057611cc5908c5f0ff60ecc06e8a2909d6061424287b28d4f14340028b4704290bc65b78b6d012608945bb85d516d22d9c5b8831708e62cc405182bb16420ecc2cc8583063a154c1e487b310ce0bc2316cd490292351a2d3c94f13160b5c20944a7929e22ca18ec4890aaa154c5728c6281272ddc5b885711b722acc7cc88a916d22dac3128e091eaa3eac71b8df31f96024c18e8b691be62ddc7d588a915663e645b885711b72024c3558da705a2370418b8ed9091211f44ba8a5b019a1c2c5d38e010e2238dc1778b6b0c4a382470b8e2d1c860ca41a88f550baa2db47958b671f961b743648ff500d2293c5a08b3f1e2a11d453c84a7064e1bb462f87570e9a347415289a51d8618b46e58dcd10ea224442f8859170a2c742d38bfc8c5b37545d28dfd18563bb41af85cf191e3254272431d9a6609ac5498ba51bfa277471f831d1b4e0b44066870b174e38043888e3705de385c7168e4306520d4452a8ed91dca1c8c49a8ae90e7636e4135833d16e2122423e8f990baa2db47958b671fea01a43168f151dc23b34761862917b60be2253ced91b4e0b44066870b174e380438882ef16d618947048e171c5a390c19483511f562a4c19e8ba51bfa277471f831d14aa3b943918935097e2ba43a88f2317523cdc35387490b721c0c36f8bab0daa26a42868a591b9a21d442b8f4c81271aac5b883171db2122423e897514b6369c16880cd0e162e9c70087111c6e0bbc5b586251c12385c7168e4306520d447aa85d516da3cac5b38fcb0c1a1b242398d3304d62a4c19e8ba51bfa277471f831d14aa3b94391893515d21cec7fa8069184e3c545d48f230d4e3cdc2dc87490dbe1c0c36a87550a1a372c6e68875112208740e184a7134e1b145838092956722a45b48b7715662dc2633c0691e2918b649a8ae916e23cac633862d17522d4c1c78c9b0d4d1a8e57989750c1a104c38487f50d46153a559ca5b1565322625b86c4915322a45b842f196d2297c5b6860d146624e4524847505e214aa4efc2d715c50bc617889de98cf3cac613860d0ea122a65b78b7716da2d9c45481ad0362318c18b85d508e6317a618c60d07952f6e18b85d5134a2a962398c5e91532dbc4548b6d16ee2d9c15283170baa11cc2a98c5f18c62df2454cb770ae2319c6dc8da71a3a0c9c19e8b6716d22db45b58e371be62a4c5d28dfd13ba38fc18e862505a203345d38e011c12385c7168e4306523b145238ecd1602) (q (ReplayFast.packedGroup 6 0x31c407a8a471be63b946fe87231c262dac2eb8ec316da182c52d860d12ea294476c84890d9231fc0718f5517ae38dc3108fcb08623eac4ff80ab12ea296c6468e2912aa239408040ab98423b3477089350e7602ac6268eed03160da426c40ed8c1a00cc5bb8a1316da182c2b8804712ea12240588b6901da18946d382d1019a002c6dc8dc114b61b24699826b067a2acc70187111c6e3b0c23d8a511db211d463f80e31eaa2f5c3108fcb08623eac08985d7057627fc6f98dfd1c32184c6388a471dca1c8c08a8b6d0c16183436482bb0d5634cc52885f517ae04845b3850d1556372c6e6887511220a9442f885907b231841f181b1035a2c740798b5c822b185c7148c211d9a24d4770873b01563134776818b06d201ba089cda705a203340058e030e2238dc761847b1db22db430584891eaa2f5c7e5860d16ce382470b8e2d18e2291c77287231be637f44ee8c211d9a24d4770873b015631341368b53071e043664d86ea81db296c4ba8c7f0fc61c245928af312b62b743e98a8b0ce6063c0d1879b07b229aa058cb7716da182c023860d14262d9c2a98b6901ea15545b6860b0c1a284c2448c7f0d561b8c2d380b102da03b2080ce1f1c4215fc46383e281eb25d43848add1516056c16b40ed955e134c26f83c90d8902c62e98b590eed02ae23e8f9915b20a2c3a08bd0808f011c5b440778b060fba023cb6f16da2f5c0558b4d16ee17d4509860d16ce091c023804d054a154c0588b7716da2f5c123804701562d3403b803281632dac15d83ef0fee06b417880eb15ba25f40898c62815f372c42a8dcc80ef2dbc5b3804d16da17d413e80eb0aaa165c1b6836b07f621cc080809f025d011e7628e371b4e0b44066800b16ee15c46dc8dc1048e34cc135833d1566380c388847b16de2db45b385530156182c2fa8b4d1f5615845f3856d00663f2c3148aab14be37fc76c8e190c261ca46388a471dca3bec39d804716da3b646ff860b1eaa18343108e3704fa3e6423e8df30c2e13746108ecd1dc2313456c87410e061d54145404796d6175c15d8047153a09540d681850f1225841f7824d08ea02bc0e981d5022a21cc07a8b8306da03b4228404796d62dbc1788b6b0c1a2f9c5098b6f18c6094c1eb809d09c605fc127813100ee02c41d8835b01da18ac08681190a520cbc2b580470852144c4bd897d18d6134a178c877013a0fea025cb6b0ac22f9c2b68a1316de0f5c04e82f109c605fc1278131009601dc05883b104820cbc1ad852913210bc65b58b6f04a60f5c04e8c6b02fe093c098855b00ee2652145c47d1fea1be41a683230df616dc7e18fb3135229647a68f391e3e17542c38f1481d72dbc2aa84e90ac215b4439835901d60d941b483b100de221415982f084fb27d4305860d164a312c49c86bb12a62ba4473424796da182c5d7803282272dac5b7825307ae02742a7817f05be17b41c1836506d215ba055cb6900662ddc5a68be701562ddc01980e3139e2db4305860d16de0a2c5b38a5f1492312c06c831c81572dbc5b585d716da09f4071828b0c1618345b38a5f077a292423a897f0aa62d8c0558185048e044c04b851a96c703646314b4d96ee12225a3cb6b0576154c1eb820095d328cc35589e316992b961dc88c8952f090c1ec8690910708b427a83dd119106fe5b98883037d263e009800f131d1c6e00b8013152d056e0ad8b8886a31c6c1a842ef85de0d42184c71b061111ee1778308869b11ec1a6432d88f60cb239dcae90e752b665748f2495732ba479142db85b62e9a066c0cd174d0ca672283289567375c5d245e38bc62dda3cac1f10f291ef606487bc8d9f088c36741b7836e2dca52bca5716f1241e53a89068f271e4c5b6444f889e2dca549cc6f16d929365e08b7290ff21fc5b645f98bf22db251cc0e317bd18d631a8b6a940305ec56c49e196e211d40338378935b26b45b6471782b61c5a473c15d11cd2576008895c8bff29fc2ff47838f062db235bc9bb0d6d04462f981108d2b1a545b647d390ca28e2249c69f092500de06380368cff1f4c5b9419f832e067a16fc513157107365d882de831f063c0e645e7836219fa2dcc3dd0b3d154e0d885528b57179c2dc4519844a16aa12eca0b04b903ee09c813b125a03ec5b1851909a5238649688e0932f246434a496d826e265a3dec2a50b5504f6537896d0279193e335864e827b194c3de873d00ca04f4228496d8d562da22c9c73115b2164a4acca6f1326194c594414980b605240954305860a1a2a484cb4318fd0b361668b688c3b18742dc48ed9c6a3082459c91910c623b2458ce290dad137626e886e915f2c944ac48a9844a0aec2f5487f90c632aa2e4ca7f00a9099637186e7047d09162da8a0c83d3301c56c40f396f216d41e384d3082203cc2e482451825077e406884310fe077c42981e90bca099243fc80d04860f6c35a887f1161099658e826490ef0dac1b68126886329bc57b843090cf143430b482187760ee43d9c5830529037e25d80de87db2c941f6478980aa17c4519475196da0aec11287fa8d771aec4db45f18dc629d22f3cdf30c3910c64848a34880f296c4ba8a5083b32db430581d886c329fc4748054833b297c36e819c83b3089459e40ef879e27a45ae40b586622e72049ca75047e1b9c5274055949a293a019cb7916ee02d4019875100aa) (ReplayFast.packedGroup 6 0x24e0ea80ed16ee00cc0238339008e00cc5bb81d501da314c1788b6716da284c17f8b6d054a26b406482990efa0b1c049433998a60bc452d8b6714260ce4113832e86732db415280c915e60a6c4a1877d03622c9c25183ca865f2da459288250b1228244b242ff96d219fc5b8855305d213d2178ca5b18a62d0459f8b6d12b62bcc5b382df05e2038c06c805516e22da433f88250d56278c47386bb1792164448582e907490bc65798b3f1682314c52d82df16ce1d4452d8c5312b62bcc50987fb058e2da441286ab13ea1f4c0498ad50fee1fd434c829b13da27ac48588690f720f6432c819b133d0b7e4ad822716d22c9441286ab0b120f6432c899f1356066c140c8ff0bc9024e5b487d313ea20945798b271516153c29580930c9e27944f3828083ab03b45a181d4859b09ac69988f50de909f6135833c83ab075413e8b67008e091c5b842a79df62ae213ec0ed16862dc413e81d516de2db4116822f06722ddc5b38b4d0aa6220a13ec27d16e1065e1d7819685170f741f3428187b21ee4434427d83aa11b45bb857116de0ccc2b0856d01da284c019804716ce29145a18a2f16da2cf45a680e116d62b943fd82c705662da459289f50d5609f41d383bb115e10842c1895305360b5c485819302aa1ebc4cd427d8b3e10fc2e28a6c83ab07545b8409394be27d404941d581da2d0c5bb8b6f16ce07545b6804704fa08bc4d2427d81da2d0c02381d516ce2db45b78b77169a154c06489431861094e135824d975e34ca0eacb710066297c0768b4316da2ddc7e5804716ce15c45a68b69164a1aac12686ab164a3b146d382d1019a347419385bd1b720cf45598e03175e34cc5558dff1c32184c005871106122dbc3148b431c6e31c4523872716ce18940ea424d96d6175c3a8822507ce1b0c0718bf300aa27a45ae41d594be38dc76286211be6185c7148c211d9a2c0439d8b6f16da154c3148e371eaa3b647708c4d15b21d040ea8c930cbe1b5470485d70ea208941f380e30d8601545f989e916b907567fa8f211e723d3452c83950e9612ec7a487071e2a17541cf82e917a903b607681d514261fc44ba8adc81db2d9c0238b7701da07545b88a13049a2db406a82530b86201c2448ae5052a173a129c7f70c762b742518a8d12fe2ccc5b8825315ca160a123cb6d01aa2dbc226827c83ab2d9c0768b770066011c1408b690d5623d41238b7111ea284c3f88add12fe07545ff82df09462a2c57282fd11662dac5c783e707761ef405841d594262b7447a86650b1a1ba453a8b6b03aa14bc129849f0f790a065b88b6d16de03b45098033008e2d9c140844d01aa09f2140cb69164a2d9c5b682a5009a26b45b587d313ea29d456e8ab50aaa1fdc547427d86660d6c1b28369087e245441040ed96ee00cc02380ed05022db413e8b6885032da435588f5048e284c13e87f10c762b74545897905fa2fea13eca13049a19fc1d38af304fa1fd44ba848914460a0411289f516d50a061f389f516d509f64ba8adc849b31fc4ba86e30dce153c384424796d221ac166421990c62bfa0cbc5d50b3d03b65b7803314262ddc5b3824d01da2da43f8819709da284c10c8b70832f02c456e40ed96e20934123803314262ddc0238b670fe22b7413e8a1316de0ccc572855314be13d45b486ab11ea2c943f88add0dd225ec4be80ed1326190c5948b6b032e0f9c1d38b9484fb02c45b4424d969a09345b8424f89ea1fea126cb67048e00cc5098b77008e15b42b081d916d62db45b7855306662b9427a80e10ff60acc5b487d3164a27d453a8add0fee0b5c14d855512a60a9c49b84210b8a16bc2d1424796de00cc5098b77008e2d9c5b8824d048e13b410c866516d109365bb803316e22dbc0238b6716da154c5a68b6d14be2da4355824d16d2038c371875116d614ac625895311ce27bc1f6424d949201544bf89e917b20e7c29342478dd207545b44219893e1fc42a9881d168e03b45b441d58fe2297c02a8a7714fa29244be89d11426163447a86ab16522dac5c7882f0bae0f9c48886c317e6149c50389e70d99074e5b48df30c4a30ea0d1c94f01e9063e1b28b90808f14b4023415d9d860462069c0d30616100209ec52d008d045656c8c14822714b4023404b9e723d32023cb7116d204545bb804b0226011a090cdcb0432373208cc5bf04da3b6437541138c1a1fc45fb860b091229bc47a86ab0f2604045b5846d0bae25d409e811302321b94090413d8dd22c7a090c0cb027904663558a6f022605743728958822b012c023860d0dd231fa089c227165210444a783708203218c55040f594b625dc079cc1d0d1d03b656e87d3189625ec37e89ce8097011c025829116d210f433240eb9c162dac64686a7117d012e025860b16ce011c5b486ab1426183452f87f111ea1ba464e889301631ba44be897b17f5012e5b7804716ee00cc3068b6717162cec52f86e916e225fc4be897b077a02c45b58b6911ea2ca43328b8f051e0a042fa855301d61aac5b5897b12fa25fc52f8b6f164a012c1668637040229d40b882ff12c2279c11e82e90d1103ae24480eb009a014c4c940b18b1a2da2023c04716e102ae6288dca808f2db43058e370066284c5bb860d1b4e0b44066800b0ae236e46e0804714b625d43648d3304d63b6419e8ab31c061c440588ec308f62da40768e0b129a))) (q (q (ReplayFast.packedGroup 6 0x2da43dd856f09b6135c17086971069097611f825d06d5064e5b486ab09120ad42678b1311fe05c434485e50d5e2efc32c819310b61ce461b8bcc848f2d0459f8a450ae612245b489f50d5625d452d82ad06b62d0459f8a4516d227d4355897514b612242b98171096a05543578b9b11fe22d41d384d708421a2412385e515da1f0a1adc4cb0b6a0dc4344894f05ae2b8c57689890bca23fc39942ad89122da435582b509a62c4c47f83710d12253c2f282d715da2b8a140c43100120c8c1ad822710ca2ee41568689129e0b5c11f8ae117922bb4140435b96d6072c191857300122da421889f50d5625d452d8489055a253c16b8ae115da1a2450185e5106a32421a6c9190fe215fa191c4891745002653e8b2d124e0022156c48908420dc45cf40e781ce1c6c0724295836206b427a85b884bb2dc40e9c34315c9072e24483af09b9044e4aa87608127024c5bc404196ee2dac020858d16d101066d382d11b7237040208d1d064e0cf45598b6b1c1203347018e17111e08745bc8523175e34cc555886f065238dc6108a550126074c7678b0100161c441a88ee70e461cec5b68fcb02260db47cc8ff51eaa188456c87410e06072c7a68a5913522eaa123c94f1316277a0e5cb7909120972020c57303962de45b385230082144c2aa87f101fa2dba0e5c1cb008e2de20e5c21d1b4e0b446dc8dc116f2148c04980411f96094c19e8ab316ce15547618e3716d638246d382d1019a380c70b888f18e2291c005871108f63b64772872316e22db47cc8f550c42091c0d881ad0396372c286886f184224d40e9873b06da1bac56c87410e060a547fa8f9906be3bb43778f211e723d3452c89a917550a565bc848907922f62123ce3716d638246d382d1019a380c70b888f18e2291c005871108f63b64772872316e22db40648b7916ce3d543108b691be637f44ee8c211d9a24d4770873b048e2db45bc84891fea3e641af8eed189a2b643a08703175626a452c825d1e99091e12385ce84bb3ce478f85d518cd091e5b685c3052a08b41e4895c843b148c01941d39c12074c5b5410d9e922a2442e810d0ddd056635884aa82130d3419140fd92ea2d0c57040fb9bfa0d6a020cda705a236e46e08e0916d6024c2918b7708fa122401986211f963e6402380cd00162d9c5b48df30c4a380438a8e171c5a02b47aa8253067a2acc6fe89dd06520d445b8856d0ac201045b78ec50ab201343148a471db221cc3938ee508b2115477d8f150dbe1cec55c81210e82143438186d50dae3b347708c4d1e3e3ce47a68a5913521d6407d8b6b0b1a2da207dce370cbe3eac6498fb30e0e03f2020cb7716ce024c244804701f62db406481590b6a2c4c265816d17362db415283bf07520f141d583c7055a160c0208297021204ec44241598a4600cc05680fb16d62d9c0498b7716d218947048da705a203346f98e011c2e38b46dc8dc104a60cf45598dfd13ba0ca471b8c2114aa296c005871506a23d547e580471f32188478a8ed91dca1c8c25f893515721d043818e3716d612245b486251be638247fa821d1f32188476c8ee50e4612fc49a8ab90e821c0c0ac421d848e3c7c1b6865f0daa14346e58dcd10ea087426b85bb183a0fd412b86f0848f3e6479c8f4d14b226a42d441599c6e2dac3128e090c42224428686d50cbe0db478f8f391e9a29644d48baa81f72dac2c68b68815b2d9c0238589048e16245b680d516ce0a94049852316ee00cc0238b710ada158405685610ada2db406a82a5022212245b48bed06920d7c4038435085a302c14c85af09122da415986ab01f61b7c12e8944815b02b42448ae516da0eec2c18447119902b6056829902b1091e1238b7082b3044424483ed088a0acc36f40ad89122b942b0856d16da03545b38111045e13d42c18915015a0dcc36f8159153d16be2448b1309be1dfa0eec94f0eed02b65b680d516ce0a9414b8447015a07722d4cff51755169e1ec86ab128916265b58b690fe2218c48c857f91ea20ba166c2cd16d903f67a480fc8adf2da445a88650f461aba2adca4d089e090a296c2270b3d075e0eb8b688a5308a43a742cf96d2218c35588f50dd205540df82ce8a3716ec5cc44ed96d62464431836889bb16ec5cd44d983221a12223cb6d09ea320a214c1bb1052139a1c8cf49072107360e683908127148c04943ed819628aa1f1ca551dc9096612c884687af08ac2d441d78d5623d40eb42ad855a16ca1b4cb6b0f7222d41b443a5879226d21c7cc2309550db676c8b711d9e04647708ec30c5231321b5cb6d04922f2427a8ca486cf16ec506432d8c2e13720e0c7af03810666196836681db1764598409381da2d0c04940eb81d606621b4c4ab18461f9a1adcecd065f277461042ff90a6179216fc85110a62e120eaca6f0ca6264a049c1d516ee011c5b3809316d62db411285d70ea2037406c82010b3e1b0c5f9867f16d1024e0ea80ed00662ddc04982df16ce2db45178a43044e0bfc19742df85be024c0ea8b77008e2d9c64187f715e6284c4ba8ae30946065a19cc6a90d6a1a4216fc09303aa03b4019804705be2d9a178cc050b410b7e5378af314862cfc5a082df148629bc5b6895b15e603843fd833916da03845b4867f074e111c1788b70867316445b4882513ea1aec50489650a9e1e643dc89ed13d629ea178c3331455) (ReplayFast.packedGroup 6 0x10fe185837e86cb0d94214442d8ff22dba211c84b0cf1107664c811886f301741bc4417897630e47a44403880609021feca7f0dee19021f0cb771f5611f445643c58d1e223427343bf8d560ff2079c4d707b203ca1ddc4b30cf90e5e41e8b6e86e72ddc2ea8b1086db019c16482f886d72ddc2ea891686cb2dbc62b89bb057e00a42e6435f8ba211c21adcdfd13b63082196c5bd0c7e316a191c5d916150c765bb85d5131d0bfe09a8abe82fb2ddc0be850511310be62398c0e859f119c21f42b59be637f41968b68855b18345bc429591ea1ba434942819c520ca212ecc690479093e13587831a65091e3f882cc83ab1b940ea405194de0142020c04116ee15c45b8421d98aa2cd20efcefb0e75072e32f862516d106be5bc84890baa10420c9cb690b3a189432f411594c619ca086c41d067903ee54a8672808301045bb40e992160a943558bc881bf0d0c5ce405197920afa020cb6b008201444318b6880a32dac5b4834d0081001e7a08423000d01160c58257108d01065bc804116da037c4d88045035e2d9c028860d16e2159c113857316d603a44dc82d716d62b746258b6881d32da443282bf0492064a06fc045044e01045bc89bd0baa2cba028cec316de01040228b791fea26f40d782271c6e2db42b98da705a236e46e08e0916d603340058b67136226e479585d501d23f2c16b897516e23b645f3810d0c1a182c209848918ee2b747aa8513039e3e642748b691be60afc03486251c023c5438a8e1708f638b46388a471dca1c8c25f80df1df62ae479b87490e06014419e826b035234ca028cb6b0c4a382455980fb00a104361138b2e81d3300c303859e81bf3bb40c58365160d01467708c4d1e3e1de47998a5901be04347a4817b02e6070a022cb6700822db45bc805116de26f44d885d5022a12242aa84e916e2072c02280e917ae064e5f385d5154a064a022cb6f066e01120e5c365089504565bc8041137226ec16b85230ae62dac08a860d15ba312c5b4411596d22dc45bc804113722db40288b6f137626f45b589b704921224074c5d50b3e2f64117822d07f5014602089b116f22db4028860b008226f42448bb516ce175465486c5045a16c45b881d3100e119c475829501ca10fc074862b10f501460208b79137a38dc5b685731b4e0b446dc8dc11c122dac066800b16ce3d544d889b913763fd42ea80510c1a181c5eb85f505ae25d420985170c762b742898aed15ee1b145b48df309d216ec3128e0100d21c5470b8f151c5a31c41a88b7117ce3b6408a8b690d5625d44dd86dd0352043c0f68a791502325a08acd3308e6269c62f826b160e0cf420b818b15661434394886f097e308452a8ee5022a3b0c2a98192822b2f9c2b9897505ae2b7423e8f991be62da47e585d51e5611cc4d38b07082e062c62d8efb1bfa27746108ecd1dc231347d5811480a301045bc85d5137a2db45b38b2f045e08b45b880511d86318c2a9405196f201044de8f55136226e44dd8ff50a4612242ea8b2f16da2da46f986c50b62014471b80691e2a2dc476c8be716d618941168fcb1e56369c1688db91b8238245b38473134e072c1ff8b07019228a40858117082e25745598d330a1a0d7c4378eed18420be20e5cb79008226f44d889b9137612245da85d5165e2db45b48df30d8a16c40288e3716e23b646d382d10ada2f9c117847d1b7237045b38473134e2c1c20b8c5b03963bb41cb835f191e21ea0e5cf551f3201044d88b6b0c4a38246d382d1019a380470b8e2d18e2002c38a83511bfa148c7e58ff51f5630aa0c9c31d035a318a09eca1f16b50146116822f00a2256c57982490b22318c5b841139bfa2772020c04116ed039e5df8a96815b044c4cd409396e23b643148c80808301045b5809316f204f45b380e716de15541918489015a297c0e582cf16da065c5b38b6f0aaa12240c98b70839712245b78b690aaa2d6426e816d086a10ac5c683dc8327179c0e984f481cf148c4ba8a5b16d6024c5bc8489027a15cc020821d16ce039c28985550326072c5b380410a46024c5bc813d043a15cc073819309122d0c5228b3f16822db40ef85bb09a6137c1d786c483bf2dac5b489f50d562db4289897514b612242108689129e2dc416b81d315c6077c1138865047e038432787fb09ae0b1c3dc884310a20bfa0efc2d716d21aac5b685550a262dac0ef82d716d21aac5008b6d0aaa2dac15280d5048e071411f82490c9e13d42d38299058e1472123cb6902aa1abc39582e111b9077e3e184d70ade147411f82c7154e092412741cb95c22b9c3f88b6d16d21aac4fa82d7000207ac21083710ce6038426984df079e1b1427a843511a201845b8419389120e9c2da843309be134a073c52312ea296c5b5809316f2122409e8573008208745b380ad16d21aac4fa828116d615cc2448b6913ea1aac4ba8a5b1686291459f8b4116da072c073822710ca2d5c21086891402253c50182d716e208fc0e980e10ca62f24327836b0ff61ce447f84d7052a0b1c3dc83e103bd039e5a18b6d16822cfc522857309122da43558a5b048e2b54562819309be138c28380e709122da42b9817102da12d40aa86af173622d41d3843707ba135c61487c081cf132c2da83710d12253c5018b7103a60a540738a0116d227d412e836b113a08fc0e286ae84bb2da44fa825d1402)) (q (ReplayFast.packedGroup 6 0x1c6038807b080900ae015837486fb2dc41be8377142619423bbcb430b711cf652f86ab0e791db65bc819707ae17545b9859f14be0e8c02a474b821e297c4be82bf00a91cde5b585d915951a4e0208b728ca70e8c1cf8a8516e519464bf833515b912c62588b7886cf0a1c148836716d203242ea86430746167a1ebcb790baa0f5a2e1cb7106262aea2d0c8f90b1f1f94417451180b60dda21dca7504fd0de65bc85d707ad0a2e1458b78851b2dc41d8857106f2170a13fca4b18b22922138c27116ee12245bc421b9692186410d4271968609c40718287051a0a4413f897f08762dbc06480e116d214445b98b7716f22a441f4451191ea297c0ad86ab1492264c4de89b900a616842dd858f0a211036537840c885b10b41214245848a2de221dcb4304fe10ec5bb8291050e14a41d18b790baa167a1f4c5b507d115062a089228a5325d44b7427f84fe2dcc148828716f216d450642ed96de1164026878081bf0bb406f427f96d209fc1a68b6a8a2318dc0b88b61156e076a13fc51116ce0a3414880c9050e2de413f82710bd6038c06e80d916d22d0c52f89930ca21aac34988f90b5214a4143829101ba005c3694529847a09544e482bf12f62ca46208a0c8a230a1c1468b7904fe09c42f580d901ba0a4407183b712122dc45b7860f0a522dda182c2e70609142e3298a7085bb25f416e42d385a6142c288892c8cf737346e58e1f1c420e64467859a8c6b201433d418196d6060431a47338cbe1bf61cc86fc8abb2ddc2ae84ff09ed1c9e5bb8567093217ba38dc39f07d6102a34ec91f058e24641838b6a8c1f28b411e83c905d70bac5ce43e98baa0fa2258c5d5096112ae255860f0d391c2612188bd032a210232ac7d112061aac61284de822b195408a444196ce197422046fd8c4a086c5b580031692090219ccb6716ea1bd20abc80d07b20ce412140d1819a0b6c16882e51b72321c6d2406381a2010c031415182ae0544315835e8c2b0894089cb691be6044a267c2a90c2912360b6848d099d1bd65b387db117a2252377c2bb181d1bb64d884068dcb0b1c48c82968daf17545bb42af96d638243128b8680b3016415746cd8b761b0235fcb790b6a1224277466996ee175c24489fe8b8719a4120423595ea08d22bccb6d0b06170a178cb7905e215e20a7c489029d1aee18b84730815053e120853b029d1a5e1d384488c872dcc3748a5f11ea1aac34b864285930b2403381fa8d4f014c5b746a596ee0c5c3b246a1845208ac323434f92760d3c5b34435862e10d2332ca6105f60d52272c90b11ea139216dc2db1b9603341688da71b4a2f3c6e643df87be2dca1b2c36516e506fe44581be8b3b00a42ce4471866611c2056cb7314de02b2079c0f316e50976181825c833b26c40ce45598cca2db2031c01100c512b60b58558885b10b45b340e994b603a2191c32316f102c662980b082a7058c0a9443f89122dda21cc43f16e1078e36d81e2852b0a545b64197832e2de21a6c8630699086648d8218820304045b643d796f212b42cf432b8d4a2daa171c32b16d9033e1d583d6818b0cc41714089818a022204ac3b5045e033c04a438f96d60e3c35f41d3893e074a196c32d09c1007600e801903dd007e011801f03dd10d62f08400879b3e64376434385f600ca07ac0f516e502de1a1834904460d0c43e85830e9d022e05b8b6d011610e421a8b79079a2ddc100834916e102de21c843516861fc405b83cd16d2163c14a408b802a003421c808a816f10e405b8b710692022a34cc37f006a0dd234bcbdd16bd162e2f1858a8d2723e45ee460f844e178c2cf444b96e2112c18b837e89ef2ddc33e8bc709ed0bd6379809082a72d9c2e38afb0c1d053e17a84d2829b053c0a9814d0a751a165b3860f8f4a24fa28dc4870c1e0d1c28d46658576088c14942518cca2dda039c07b00e60942195c509188a0caa2f3cb710ae2019c2f38aba87af02341eb42e386260b8a33ccb79075e328a339cb770402199618683f28caf005c00883c90bb20ffa327c05903f51906579857a8c3b316c31f84e089cf2814278446396ee175c4ce413b8276118c09644bb86260dd21facb7709ce090216cc24105e60fd2048cf4b097502260488088814f029c16c4613922224842f243df8bca0f7a277c4ef16f117b62ec876c8bcf2fac1bb44a596de256c5b78af30949145e5bc85d504021b12170c51713420b822e9cb6d0a6e1fec11780768ba329d459c45cd89122dda2e4c8650cf5018e0de80628b8b37f44a68e19111d16e64ba896280ef2db415280768b67007c00c809907d610122d7cb691206195a2d4c6ab14be1cda2d3c6dd0b91167611f88e90f69163618b8b06889311241f6458995ea2b7a003c0071e7d15ce50e8b848ab305cc32c8b968a9704d451345499c161872291cb7106ee2fbc1be42b794221754360421596e626ec3cf41ef842a18fc5b3414583de090a095c53b0a02016415b8145025514762a489288a37150c4944517906a268c170411596de2c1408a44ef8bae1042273c53b061a19f226fca6f0cba1cc226ec6a11605078e48f81e289b719742a540e794b626c426b80f30a3630744aa80e716d50eb637b879681bf0eb406f443f870610fa265c4bf0e7d12d6461869088e311341ee83ec87fb26c41fe445591e61ec433b42b185622022223c4ef06c9) (ReplayFast.packedGroup 6 0xbc015424f85220a1c2028b790baa167c0718a9112fa25ec5c08291050e0f5c1b38b78824b2ddc186850309ed048e35b8a5f0ba1044e3918ed91dc9039e43e8696806f00dc5bb40c3847a0f2460d40bd88e6028c1888656810b0c9c19e4037806e2dc201fc2af0d1d00de01b80850c2a369c1688b67044e044c112822f17ae160c0d88285034e0a0c13a8b69048e36e427087f71b8209ac193812318b634cc68e879f007e02f41e380b30d2502f65098875003e00746e68313017a2dac492800114fe27d435e80c30e8e204c30085e314ae031407340bd8baa11cc47e8b0716e607bc05c8040807f0c9c68e879f044a2dac1358d33124a00045b4822f044e00fc0328ba1023a257c53f89f50d7a1dac38f87130e321c7448387bb0c02178c55e86c514ae02f4620403f9b9621d400f8313007e0c4c236880706e900fe1278189157a04941128b6b04d634cc49283271a3a08bc1138253007e2dcc30085e314ad04962ea84730249093e18985d509e1044e01b8b6916da1fcc113823316d9030e49285810ed61c6448340bd93622dca01bcb69052a00dc5b5822516da23d41358d330db62dac1128b6d044e247c34a4037852a09ac6998227018610cc0618b71052a093c1938d1d04d634cc05e861516ce089c11682a5019200dc2368c7b100e044c23886970002170c3cf8b6f16e61adc35584eb03520b5c1f78123047e047c2c086ad0e8e0b2201bc295064e34741358d331b4e0b445b3803708e62dc201bc03702ea05ec14b82a501922a1c2e94297848e321c6dc82cc806f0a543cf822f045a2dc41938d1d04d634cc05e8b67006e25fc1fd8b6f14ca0e3c3b787470e9a1c6429f82970eee16e452788d513ea321c4df8ac70b02241a1c7c295045e08b45b8803707f62dbc3cf80c3071e196439e8b7300d10e3e14a879f04d634cc1938d1d16ce0a940648a87045e08941168b711b4e0b444bf83fb16de299414b86bd14fe094c3bb8b73048e321c6dc8dc1071e373462d443396da1b6c3cb42cd815e0ad2091cda705a22d9c1238c871b72224415a4037852a1e7c1938d1d01922d9c152822f045a030c5b8826b1a66089c27583ef023e048c01b8b6f14ca0b3214bc29504d634cc1938d1d16ce0a940648a87049e10cc08f85d3052d10ce5b883170baa0a54117822d07f62dbc532897f0f3e09ac69980bd16ce257c1ff8b170492283c5088b731686293c24986ab0a3e321c3ad84fd05ae160411f4125890a0dda061cb71052a0c9c68e826b1a6618546d382d116ce242c47a871d16da091c643822d045e03246dc83ef1b82049408f812318b621d444882c9006e2dbc5b38615052a2dc41938d1d0e3a23d45b6826b1a66242c06483ef024a047c1238da705a2321c6dc8dc118b621d444882c9003e0074091822f045a093c4d6872f18320b344bf80c30baa10ca061cb73175a257c2ea83170a3e030c1ff8041137a112201bc3271a3a013401b83fb1396257c174825316e5112617d868e88670c5c38d438f849e09ac699822714fe2d2c3b58a11102618041adc5e308650b361358d3316ce31f4089895f0b4e25d45d68a1116e6122a164c22f045a093c1938d1d04d634cc63d880712be0f7423884490d7a039e5b780e716e5093e3068bd7049d0abe17d8b58852b1384123829516d624642e9429589c2091c113822516d21fc4119cb43052908263748a92817b18546d38b6704122dac11285d716d237cc71a8c21017a08245b5822516da2da411387f1059902f627082af06b637f433d83990466143419e8db9142602f45b881fd0591082630a8da705a22d9c113838f0ee62db4123822d044a08bc27a8bd709c209ac19384431a6634746dc892501920a946e083ef18b6049408f81231b9a257c1048815103e1af43008b2b165a162c5b68a1316e2201c25d458b957a178c2c583271a3a09ac699879f0bfe1dac38e871f0ee22cfc3c48ac30ce11dce48c85d38fe2089c2bf8b68871f0e3c0308b70871f1f9c2e98011001e369c1688b67044e2db4123822517ae28a42708b6904d60c9c2218d331a3a36e449286bd0ee637044bf8c5b1b96373442f8815103e0e3c30088b9165a2dc463d86dd14fe1dac3c487708ba700440078a131b4e0b445b387e716da091c5eb84e104d60c9c2218d331a3a36e42e98dc1024a047c62d80c3803e00746e58b690baa2dc401b831716de0ddc38d83ff080201b45b98a1101863174616895501e91f9e1a68b688f870e9c21947c196e60afc33f461596ee12221adcb6b1c1608946f98e3506b503ae0758c20848f2db471b86151841044e11384f502262da45b6824709c11ed658f8b68822713d408988ec817302e4060840882271e1408942b59b82316a119cb6b1c1608cc70f89da855f2da46f982b518420abc1128e348f5f305c5b5479f84d61b746994681913e228441d408d811a1a023cdc9bd075e1b22299cb790c0e08940e381c90a661b4a3cccb6f0cba29ca3cbcb6d12361a5218ecb770ae20c72034cb790baa12240344541866a15023c4cb3f14d209fa2c4cb7916ee2db424485b50b1106165b58737014606144af47819c2e38b22c4cb790baa0e7c36244db95f6136a2a7c54f0b111dfe071852918b216e2320c9750c811a0e3dc86828efb2de41cf890c86f32de411283788ca31aac554440596ee037406c820116f1))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc3fe872d018106e630585eb08e206b40dc82ae836b2d0c1d640d1807a0b440668e3704a211ea01ecb71007a03446d38b79036a2de40fd83331686369c3f2897f04220d345b4421184220b943cf8a0f00e2084c0fe4211852e173432241fb96d60d345b441b5836a086470181a7061217141a68df4836b2dac0fd82db1b72173432240d19c6e11ec068800b0e2237cc700403d9b4e06d417280cd0016084401e82971c061c44184894d0b8a37d44318da711e624642c740d181a22de2128c00b0e2237cc700421996860334172826b1a660eb45b44217821e27243ad871683fb09ac699833312fe094c53f8b7309f2033c4e9825507f507ee70181a7129a0c220d3c00b1c061c4201ec21116f200f45b5834d16d100f61088da70fca36940d38b71005e06d417280cd00160a94026805f0572089436c829f055a2da46f988f31c021c44184834d1c16385c716803d169232841cc82190dee251c435886d14ea173410b810f14962dcc3bd852116ee0fcc1288569030e0a1c0fe836f03f5086615c802f1b4a069c1528225053e17d42fe82ad0db2019c0c086e9043236940678b770ce615c40c382410582069c0fe864e84332dcc52f83bd0782278425c85631259085e23a828d16ed08460da82e5019a002c71b847b0e2237cc70041b596f208441358d3316f22d0c6d387e50f3e2dc40da8da5054a2da410c8b6b1152084c0f18b2910d621b44bd8a0f042e01c2108c0d10421085e53f87fc830301c40c083c8842338dc23d800b04221c420dacda500be069c6dc82db0016085c6d281ad1b4e06d4064828f078e11341818a2a878f2de447c826b1a66247c41783c710da2da21e3cb430db60f245b4821910d601c453a8a7f09221ff210bce3708f61c446f98e00842709ac699866f12fa13ea02fc05f05ca0334005821300be0b94066800b066e003471b8e3500c636e46e0861d1c061c4418485c5129a0d346fa421388f61c44108cdf31c01017e19b800d042609ac69985cf00be2db471a8db9168611ec3f887930421084e5b38da505a237cc066870f1c021c4423d83091c6a1714031829684230b6c6fa800b1c021c420c1c2170422084c20d402d805a08f20b3c18302cd072e2d281ca87772da448186ab0f9e2d8431b43b99f321d04381883107990e8e53286e904fd0e3e03084508397072c2a44375943218b430c859486d72dac05182bb0f5e25a218fc5dd063d0bfe06482bb05fd0d9e064896c86c32c942c2435f8baa155a1adc663185e143a19ecbd516f10c4e1dd868a80d72da43548be2806b00d40358450862328445bc430d81c61ba4149430b847e1e9431a426d84da3b6437542ed889a0fb2166c7eb15fd0a6606682db05a20b946dc84431b49093e533836a846f1ba44c9417f96ee05fc2828320843f088c3a7823c841f2ddc24d891683cf1cd439c4185921623cc14c416183321844084412d88d204b208fc17b1195047679f8a1b1e81046e5b78a6f0f31036606c88f516d1045e76c8b7102261ca46048a4681cf087c19f40d996f22dac5b682bb121603645bc8b6b03b22ebc5b9858881b3039c5bc8b6b044a046c06e80d9030a2dda073c3ef035a06c45bc8b6b07922dc45908b76811b1d6c3ae883a81132dac2eb853c80e303245b582bb044a17b405185d908e60c2c56880710482007e09b805b026500160028da712062da2002c2d1065a00145bc811716ce2da447a8c871b72370462d8b7116ce23d40ec8b6b16da182c1938d1d18f6007c27a822d045e0ee423880e716dd007e47a8b6d064e347463d889110ea07645b5860b01961c74392890b0532250c08f83dd08e22dbc0738089011a02ac5b981770d6222dc54b801e81cf224443a88f516da182c1938d1d0e3a1cbc39280e716e6007c0ab89b11401045e4818b6881831fd44be8900800b00145bc406d881e03040198b72800b0cb4168800518b637046dc83271a3a01b45b3881711ea2da2036c90316d100161668161065a37340f38dcb16e60c9c68e870d0e3a1cbc392863f10ea224442f8b6705da2dc4239801f07460ecc1da805515021d5c53c806d00420c4408e8a790eae2a041938d1d0e4a0bb431f8b671b9a372c42f889103ce2dcc38e8021000a0c44055811716e62da4358880d0c4d045e5bf811f022e01dc47d824f0c7a12d208ec0ab16d6028c28f86890d2208dc1078b8480db18fc5b38dcd1b96217c0f38b730e5e1c9461681f1046e2e1458e8b68803f11cc176863f003e372c5b9830d00420c44365806d018217b41ff8041023a0dda188c30b16e10c3617681ef01322dc423983ff062e2dda176c5d516ed0b360b0832d05a22da448188f516ce321c6dc8dc118b60e7c16685d516ed0b3600f801d07d61b2c5b88be5061616cc0f7416182c2240c5b44161865a0c9c68e872f175e2dcc5bc870d14fe2d9c0b0860d149616e44bf82ec82c30cb41938d1d0e561cbc2d389bf02c2241c4e18baf16e6242c16688f516d10b365bc832d064e34744d68b6b0f762da45b589250d7a21a45bb835a859316ec3444161938205840af826b064e34cc68e872f06c10abe5b382979b7218fc15a42958b8a31c2148c6e917a50a1e1cc8b4905190a0e04587b6805f00bc5bb42758aee0d7a038cb6b013601c4125424f91e223ec5c2402f9686093a00bc01700222de424f83ca8057) (q (ReplayFast.packedGroup 6 0x286412c4159916e056228bca591fea1c82287cbeb16c91436433844884db09b478f44439b82110a1d1cb4307450bde305881885030bdc312828085ef311c17b421d96e629bc17d821d11c513c65b88c4d18662d4c27843a392ea0e8a284c17d07e90c0e6f985c485ef382c70983b9060501d617b85b500e90cb61f1832c83f72c640fd84488a073b3416544fb988e219a0c3cb770bc2061a095c53b028e04aa278c5950325037e24a80de89d7175424486c085970c2c165417f988605fa1dccdf318850a467fa8b7707721df478a82ca80a70134029829089c32de42ea84990d8113465b8831708e6179a25dc22f045a191a25cc62d04b512d65bb85d5040219f224dc2270f69124e6dc830706f6124a196c2a712660cb2137c65b04dd122e4d884d687432dac04b83a0888311d44b644379d9e3b646198ee11e3e0ca479c874906823d347a786211e563cca090cb6d0dee17e2073cdcb1b9a048407381ee881b2dc42b3840c886706046fa85c4885b2d9c08d842c88172d9c57d853087e72b4c5628630879b019421943a1958204c21cec2c112d50e0e76785be870326f42cf436f853e310c50c80aa86b317542c64347908e2dbc3148b708317062c5b84345855a0c9a19fc295052e369a19bc3170bc211cc58d430d81461aea183cdb9066d0b2e19682ad9db23b8211cc46d12d908ae031823c84470184183417f9162229a096cb6f07060bcc1ac402996de00a4109823e81b72de42ec86788057036c0158b77062e121c22085670bc22de430382250d8612bc1ce40db80562ddc18b8567068a0d2c111848a813729945a5407998e22cda015cb77062e121c220802b0a76159c35285e116da2de404d897f066a0d2c32383470d422dbc1e480a10b0e1b4c03c8b7314b6036c239805b07e6038c01a85228137026c23940db92921bdc1b7409b96ee0c5c2438441005614ec2b386988117016c1c04079855a2de411583ca805705fc1d08b770bc200ac0458567090e1a9418b8079087a10dc06d83130d8101e60158b7705960c3403c85e108ce026c2438917062e157409f812d067e08e42fb8196861b00ac233809b16ee178418b840b075e2de20bfc02b16ee178433c402b879a05fc5bb8567090e1a9418b847316f20c345a28b4316da14cc112845d005630c2186cb7913622ddc2b384870d4a0c5c24d85330576181c112830d0da6187c2a3449b96da2e2c0588b68879b2ddc2b38317090e1a942f08473079a2de2249cc47123a0a621e6c567017a2a941e643a196da2d0c3f8891f0dee0b8c5b4439d96f214cc249417f813600645bb8567090e1a942f0831702fe2dcc1ce83eb08e6102c1d083cc8927181c247853889172ddc5bc84990c0e1d943694485844a2de2238c311096111a616382bb1031016609b805888ab19843534295852a316c5598aad010911266f98b6916320bb43128e0b1885110e62d887104d511065bb856709ed10ce033883a822b04545b7440f8baa0c5c552408984520222206c31708e60f32202c45516cd0fce524827f06222c821f6c63d11790fa6166894c879b2dc4323854504790f1e4818440875b0214621436f8c0a1834087436d92b6296c343436b8dc6186a1b0cb690d562c942d7435f96de19745328630869f13445f084cc830f061c5bb4071968601c2135c26b18b62acc556827c866f017c6e08ab3052e369c13e419d8e1e06720dac2b9059a1c440c081b486630ae41668711129a06d2059c01105f602cc29285bb0a2d09de02f8276865b3bf455c43299dfa2b62193cefd0e75044e52a8112861729547734309948e044a181ce2b06510bb67158c2085d7385c71742db85b63802172c2db1c05002e16d800a819b033470042cd819a380a15cc0cd00150abe1a78616853f0d3c36a4299869e37fa14ac3270b790a3e19382e484d709ac2de41a782ea069a0dfc889037d0a3643582cc843f160c10f415198020c2a0a0c14102a10a1e3218b6885070fec307425386c22dca128c35f16ed08ce5b580a3146d086e19982ec843308cc5b6420984122db2109c40d16dd077619882ea834b0e7c1f44167875e194a031c33700c502c60588b6c82bf06940b3415382be054a08fc16b023d03465b982ab057e077411f4071807a03445bc88f50dd21fc44598ec500e22de447a86e90fe222cc5b5860b050501c6532897504fe2924188807116e1078e1e784d681a31ba406841a7917a1eac40840d19c6a23d40f181a71a6609ac17280cd01a2218c32441a79c6a1e0c06880cd05a2084c6d340d1834e03420f1c8f503c61fc43c941e39a6609ac17284e1052e1f5c45981e316d5084e3eb8792842337040fd8c5a83fb0b4415a419d8e220672068c2ef01a231c20f1c36d16e106e614c8e37034e380c1778c711be617120dacc7105dd067614a82ee81a3380c4a640c188e60daa02fc26b05c900f601e8e3508f609445b680cd05a20b946d3826b0fae34cc48f86db11f22d0c284403d81a200f416880cd00162dc402f8b691be6380438883090b8a0cb40608b78830f061c279418196d638243128780818309ac699879f01820a5c1358d330f3e2d0c0da87910fca2dac0c08a7f03c6084c436886b03fa06743fe8b730c161a5a060cb67054a0d345b580c1057608940dc41fb87320074430821a81832d0c46b886d10d629d4507807114fe) (ReplayFast.packedGroup 6 0x82e5b7865d0fb2082a15bc6e309b9072e6dc81ca82ef36e468e8b671b4e02140bb42b18fe22bb458680fc853f077c1a2862912610a6631c862d0631024e0498a5882ef310c48e817681b31b6c48f80d905ed072e5b38da50c7e0eb2049cd331a3a20cc2a48f331e3e072c04940ad8b7602b20e5c4d9039502b61ec80ac845718b40e5420b8faa00a20bbcd1d188621d414f836f02ee16520fcc595053d03ee54d80fa83ef11f45bb41f3851e0cfa024c04916f10686172894c830f11ac301831e82fb2d9c48184da829b2bec599857a818b0bcc5b240b39f961612024c51500922d9c40b40958b62133a031cb3f0a95017600c86390a2d016614c8b18809301245b881868093068405980590a2a2db402483b507662dc418e822b16de25d452d879a809314545b580b300b21adc0d0806316ee17545b6805d0946167c208860b0bfa17d42dd85ad16e215c42f7814d095e12cc024897514b61b244dc85c70d561b7448185b90cba055439e87a50e8a167203ecf1f03790176059805916d61adc0d0806316ee175428a8b6d165e06bc2d685b10c0e182c2fe8b710ae2047c0a684af096601244ba8a5b0fba26e4364404996ee15c408f84ff0baa12240be831d16de031411580950a120ec402e8353009201f410589ae837b2ddc23e8f991f560e2479586210e82012c2d941a18a2a018c5bb860d002e17545b681a1076a06f44e68b7103f213ca0d0c06316ee18342ea8b2e81672ddc2448b7300c62ddc2ea858680c714545b682251be61744066818116d6189470485451c6e31c41a885d316e2018c761830917ae2dbc4ba8b770ae2047c27f84890baa0c6c18b85cb06e60ac423e8f991f5601642e1877d14b63c5425f81f305863b6459b80b307661e6c56b8ad51f9607dc5b78b6d044a2dac113890b054a16340d08045054e0ada0fbc1f9129502ce28a8b7716e2122418b85710b96047c27f805916da018c5eb8b6f12ea170c0f982c314b608945b586b715f6141c2ea82270d8216ec1f882270a2a2db41128b6b16ee12242e18bd70baa1b042dd8b7100c615c408f805916de25d40f98a5b0d6e2bec28382b1045a2b541c981f701c614dc000868301650fc636489b90b8e0e4c0fb80e30d0602ce5b588ab016608fc3d286508727089c1128b6b11562dbc52d8afb12160a9441c842c85872db4117822d17ae175406a83af08ce21f43e582c3153d07ce5bb84890baa07cc18d43779f321d041c883410b15098e20d82630c110ade5b6822516d6089c485858d03861772158c7db00b2170428a8b6d044a2dac35b8b71044e2ddc24485d5063606241f88a7500c62dbc57d822d17ae1df40f982b10b7622ac22381f70a6e0004155823e85632ddc28a8b6d17ae1df402c85c1044a2dac35b8b71044e12242ea831b03120fc453a806316de2bec52d8571023e141c116836b056e0f24124823f129e03d4492868302b220a20fbc5b116ee15c408f84ff09120c5c2e585d506362db41f781f7056211841bb839306bd111e5b78a5b15f6242c15288390342111a031c22f045a018a2eec74116da2f5c7aa87030eaa0e940cc81450b6e3f0c5a88a5910662ebc79545d38b8614545b6822506c22daa2e8c2d11b4a205a2e1c51516da2dcc5bb8bd70ef917065b98b770a2a2db45eb877c8b4f3f2c2db435386a62dba1f4cec50a06169a108ce0b07d208443c0458f8b82069c2c745bf8d562d722a5ca5d120a28d202ccb710a2a2db416080c900b2152a2bec3e31d9a0ca47708703189a1d54156857c8b1b22d436341619f863efc0d3858d02c116f657d86f48b671c0c52c858b9f322ddc7d5847d0b15169e1ae85a68473032c11c454b96ee15c408f84730a9614ea2d7c1450211169e78f83888b1f05140cc43898aae3ccc381855d0b1d0d4e024838906a51696799816b1869163e3aa8a59125516362e081448a2f1cfc41987030a2d16161d28fc30b0a06622bec3a514b215f40cc458b8ad224aa2c2c5b7028915f641181448aef1d7c2b4847d1f51158e7ce85628ad326a43ac456393523ed22aecf391e9d155e79b87428a933cdc7a742b985721c52005c00b0e29151638787148a83002c38843a59fea1be20d3cff50e0105167fa86fa81671fa40a24015802a02ca0d0c1a116dd003600683a482f705ec0d344eb8f862de203ac07516e505660ac8b6a86d713ac5bc428d923e0a320a5c4870a8105060a58140824304845b6435b86b62db2157c9bb06d502260448b6a85330a64157432d865a2dc214cc2950531136e26d8b6683432bec0d0453d91ee2bdc51a450996ee15c4284427784ee316a29cc4bf0e8104360868c428a671ea4357423794be08da266c2fb0999130658c837b0c5a148412d414596de2bec326814480c7018c14141218fe22d0c09042ad9e560ab2254c4c109521b0228ac53316e2061a20aca8b0a290ab63bc82ad1e6d0ca679587430e7e3cdc20a8f150a050ab615683288a670d345b542df96ee15c4239812b023d04762be811d05bd14866a4878f1a8d13c67048b6b18663134278819302ea1482291cb790be616c42754169894205a226ccd491a8e18b43c7863885bf0b7c42b411f96ee12242f740939d9e024a011ce21023e387a010c0230042062a0b5c16502d60d1a00dc17702f60d1a00cc0190036062a1b6c36d16dd06560ca84d88a43))) (q (q (ReplayFast.packedGroup 6 0xd7c3558bc9071101f650689f713e60b22037c4890c16065a028ca2905821fea01dcb6f06a22da403781d511ea29bc01d8b6f06a22da403781d500fa04645b48b6f06a210c4028806f03aa046c47a8a6f0d562ddc2eb84890b4616ec2da81470c0a060c4d88350830714944a2894f16521acc31b8b95037e196437082fd0e620c940e2878d13aa18ea01dcb670cba00ec5b78b670cba054c57d81f9047d053e2eb848909d60f3c0a3c1d511ea29bc35585df0a4a253c59486b303ae18dc5ca81bf0cb212b407182fd0b260954236838f0515046e1d78b2116ed04663748b1f17f621b419f407d96de0d445b4806f03aa014403e80510c162d5203ec2f7074626e459488d702322dda037cb6f06a229bc5b486ab00de2d9c48182b717920e22037c35100a201f408d89b116762db45b781830c0e25d4376815b1272076423a877f0bea17f415d8b770cd2122410185b50d7e0eac1e183a909a615342c1821f12ce0a7403082a100de1b7c0a3814e84072da41a8807d023626c45b68b6f00a225d40ad8b7709122cec37689390efe0aec53786ab03ff27a411184fd0d1208fc2dd8255064507665b78af31445060e3bf8750823701440ec407d80a201f45b78b6d12ea182c5bb81190dba283c590407d96da01445b7897500f9046605e82bb1642103c188821f0a52088a03ec5d9165e0ed41d98a910b0628e2033cb6f16ce1974014820b0d0901465b58b69069a019c5b6860700a22dbc4ba8a9109622dda028cb6916d6019c5b68607091e2dbc1a886e70dc601444d8807d16ce042e48186ab141a2ac42dd894f10f2055203ec35116de2da45b5806700a226c411d840716ee2dbc5b48b6b00a22db4303848f01dd014637186e716da181c24786ab141a16ec0288b6d16ee150c37186e70c0e123c2388929081e2ac4253864680a32d9c48181550f4a01445e1406796d62da41a68b7716de0d445b480670fa2369c68e810b1b7202145378b6d0522182c4ba8e09051e2dac31282b91d8638dc23d8295059a10cc638830904fe2d9c7aa85fd0bea3f2c0ff8f9900d237cc78a8dfd097e0cbc76683290a060c2c3818f2b0b16060c03e410b96ee0d445b78a6f16da0a44305897500ce292413f89bd021e11d45b487d11b4e2d9c7aa85fd0bea3f2c0ff85d5062e0ffc5b48e371a3a0a546f98dfd065e0a3c166843318e23b0c766830b1f3238245b58625057211ec1848b6d00d23c5425f83290e06140c2ea8489040a3cac2c5807d04c2296408584ff1066120c150841a80fb3b0c2c58a591be61074156406786a22dbc4ba8b6d0522182c0ad8f550bfa17d47048d1d051e2da45b5862505723b0c71b847b1f9607fc35580e30dba1b9c6998389023226c43768ed908ea046c5bb8da7052a0b342198c7106122cdc03e8b6d00ce0b04510806f05bd01f66dc808504120cbc14f80691db23b0c7668ee11a3a0a3c14a82cd086631c45b78a6f1e2a2804281820300f904665b4835116de25d45b682910c16056c37383890dba34cc7aa8b6b1c6e3f2c0ff811916da0a4436e847301c617f42fa88371442026416f41198236369c5bb81930231080e68e84f1189a0084616419380d23c5208dcb6f12ea29bc35589030cba084c26f8afb02361f6c0cd8203041a00a4209817b0af620340e787a5161e090c44d8787164504667048d1d051e2dac31282b91d8611ec0f982cd086631c418484bf1b723cac7cc808504120cbc7668503065206f43818f1f0b16046452c88331e7e3d0442e8a1f185a13640c9438987122dba148cb6f052225d45488b2f0baa2dda1a9cb230d110a461a88b6916de1b9c371838916de2da41a8829116ee12241a980ef0dd90a467048d1d051e2da45b5862505723b0c71b847b16da038c3fd82c103e60b342198c71061207fc1a882910dae32a2148cf5516ee3cac5b680e30dc61b9c71b8fcb16d62dbc53786ab1d86122420785d5002e0f5c50683cf0702160c78a81f11be60dc447184e5097e37f44a78155065e08fc6008ecd0f4a0f9418582910082000c1b9892e87132d9c0a9865d15f600a2077c6ab0baa0f5c077435396ee12240cb42ed82f6165211dcb6d0a362dda104cd1d03e6124c62382079a92351c50c878b015507fe5b581ff16d2081c3038208840f0d4411d820716d607fc5b78c7f08e22dda11dcb6b03fe2da41a88b2516de1aac07186e90dce2db4303836f036613940aa87a90f820e7c2588b76840f2dac0ff8605075e12c45bb41ff96d20d441c98b6f15e625d41b6895b0b2210c459286ab03fe2dbc5b4897507120d4a0ffc10f02b627240ff82ed0f5221945738207047620d4357439396de256c4ba8af30b221b8c51143898c1604020f3cb6f16ce19743cc85bc833f2dbc32c819f03cd08265b6891904110dbe1e38b6686bf1a7c232435384e6065c5bb435196e60e7c2da81af16ed0cfe0b189b91301015e02b8b7280bb15f40b58f1516e63cac2be850300b90bb65b78a6f15162a3411f8b330a1509ae5b68a2908b904ae095826084272dbc4ba8afb06bd07e65b789730425006679980191869008e1358dfd1a3a384c58c82ed004607e2161c3fb05850c7e0968148863b0374111431b88aa1e8218cc48916ed0bde3748c7e806b00d42af41839b9629640c188328587018421341498586052412042f384aa1032161c1431505) (ReplayFast.packedGroup 6 0x3c5b58b73012e2cec1d186e91362297c5c583c112fe2da4334855511ea1aac2d480b100a609c415d831e812f025c5bc8b7716d6175c5b9800f16d2122405f8553044a31941e785df07ba14b414340bf812e2da45b58b730d5623d4007855516f22ddc24483330fe2175c37489b114be0864029849b0a5a053c1e7842b11c60d5204bcb790c1a2dac5bb800f16e602fc59d86e91362297c1e08a4912fe2da4334855511ea1aac2d4823700a6260c096856b012e050c058827113f103660f083c8817f1ba45b58b7716f203645b488f5001e155433484890fe218342eb8b8f08d2168c2dd8b730d5623d4236800f066626c4217843d0b5208dc21080530292263405f40239c16384c0118b6a803b3c5468e81f31b720684638828f0662045c25f8ed916d2382c5b58b73065a06f478f835d18661f4400e40d98fe20362075c1eb133d03965b986ab060214c41ed40dd92a2052a02cc6650d19008e011863f00b102665b389030131022e18b8c5d0762022c12040cd909221341f640ad866a147204cc7e90ce9003e0078b7080a3197457d817a804b2ddc7d5810a803b34cc0bb8db91b4e2d9c68e801d0a420142007c00f01de04645b4400f81322da401288f5001e089c3748b430c910266012800f16d20d342428b6a804b003c5b68025044a2de2012cd1d01de38dc7048b6916d61894056816b16da003c0128b791be62dbc53786ab01ca34cc761897501d63b3406e828f019a0604638830b057211ec18483450cb212947cc822d17ae1274001862116ee3eac23e80e11f9602645b6800f16f22f5c5bb877c81333c5416587411e3e012c1a08755074a06640a285b71f862d4452c8f5516d203bc5bc8b77091226c43558b6f075e17541b585bb16ba04ac10e8a0b00821aec1b9809881bb313476c8ee0813302641fa40ad804a03bc5b48b6d001e2de45b780ad16ee11cc1168bd713622dac3558a6f044e1df45008bbf028e16ec1b583f90792018406e812702520b1c1b486f10f16055a0a3cb5d177627c419540ad96d62de45eb897513622eb435e8925075e2ddc3e48069015a0daa072c6dd0fbd00965bb8b6d001e2de45eb822f045a2da4077802501c23f2c1138b6b16de25d403481471f3238dc7618e091a3a0a3c31282b908f637cc066818118e20c2478a84bf08fa3d545378fab01ca34cc0758ed900b903ae00780eb16dd04ae5b486ab16de29bc00782271206084c0cd879481cb3d545b4800f1d862dbc32a80371db20172070c64701d100962338b790baa0c5c1d783ff014a10241ac8b6d001e2f5c403822d045e2dac71b8b6901de1aac5b78a6f044e25d4157851b091201a41b58fcb028e16ec09e802516de2da407785d508ce0c5c1d7840900d2003c5eb836b0b7604f41138b6b12ea051c7cc8ec31c1234741478625057211ec6f980cd030231c41848f15097e148c1ff80a506b23cac5378a3d147e1f446d380371d9a0b2c194830b030634cc070812b1b7205dc32f815d055a3c7c1a08f330b160ddc0e68f4110ba27140f7819f053100961b888e30d12113c4a781d317b2107c16b80e50b060924012823f0a1231b429d82410f7615bc32c85ef08a613a446e8709008104ae24485d5062e0b041ce82750255060e5b58b690d562dbc537800f044e06a449287df057e20345754173823a1824489884282bf19744818afb0fb605ea0a3c6ab16de29bc592895b15e619fc129836d0fc6164415f81f5101a14ca085c47d1e42012c1a08755074a06640a285b71f862d441c881930e0d03be5b480ef001e042c14482270fe20862085c0ef001e2db45eb8b7881df2ddc5b9877c81d700dc57d863f16d2003c5b78d1d006e091c32e89030fb61e641768276803b369c6998d1d1b7205dc00e825e81d3150c243892881070d2c3238083041d008e7058d1d1b4e0a546fe8e1316d62d9c58c80eb00460cec0b984b8813f27f4195400f801e2de200ecd33003a08aa01dcd1d0075016668e84c10a1900ee02c82070a19003e01d8b43001d01f65b985e506a501be2ea809f0d75003e01d860d001e123c122800f091e2dbc03e806f16ce2da45b6803b0c1a2dcc3e88a39038e0724369407d801e00ec306848f048a003c0378b6b16d22dbc5328b670cba240c1af848f007618345b986ab0fa22f2451d810a80df00ec3068b6d001e01bc3a880dd0366123c369874f16ed01be007848f007618341228b7716d22dbc5b6800f036600ec306829b16e603a45b5897512162da45b986ab00762b242478b6f14ca18342ea84b1002e11c455883cf076a213c4a78c8b05e608fa028c65f0cf616aa007cb69001e04645b9803b0c1a10fc122400f801e00ec306877d16ed003e5bb803b0c1a014424483e716da005c1da821f0b06003c135405196ee2dac0378b690076314c5b7860d00fa2da401d806f00a211f478a8e371d86382468e828f16d6189415c847b03e60b340c08c71061212fc0a38f991eaa3b647e5860d1be637f41978fab00b901f65b989b113ea12243558a6516da175403e80ef15620f3c527894f16ba038c373823f13e21fec3dd8a7a80a300ec3068b7702be2db400b8050828f2da401d8b7316de183433f89bd0f4e2cba08dcb730912175c2ef81e280df01bc5bb40598a1a18fc33d8da700b101be5b6806e807700ec5b8411996ce240c5b7865d14ca)) (q (ReplayFast.packedGroup 6 0x30cc76784371f960ab43aa83a5033205142db8fc316a229640e68f55192629143e8405396ce1f6c5b986ab16ee2de42ea800f079e005c0cb868903e203747aa80cd1f96014c0be8ec48127192c33582dc80bb00745b48b77001e13445bc803b012e0d3471b8b7316e2103c78a805d003a2da45bb800f16f200ec04b834d16e6297c5b8840f0d560d843e980ef164a2d9c1328553015a00fc5bb85d5137a26ec62582d7023101760288ed91a3a0a3c0f982cd1be617146388b670c7e36e46d280851bfa219c22483e3065a2da448187db1f32067408b84bf16f2025c79586250d562dc45bb800f00ba089c112822d0c46382414181cb0022197c06e8c331d9e10dc7e58f1f055a162c79981cd06ee324c20581c280bb2ddc5bc85d516e2003c00b8ca901ba3d547e58092806b2da44818a5f0d5626f44dc89bb07021b34113803480a32dcc0078b7914be2da43558b7116ee0c5c23985d501b2155411681ad162a0f3c1c0816911c61a242468c5d0a76138c1d88510807f149c0f8801500ba08b40d68ada80772ddc5bc84891e2a34745bb800f09a207cc14782cd1be600745b48b790c1a04041a68e37033a17146388117097e2dcc52f860b1eaa181c7e58dfd1b723b640288129136227d401d87db0c7e030c5b9801d16d22de43068b77001e040402889b113ea297c3558b710aa61554045825502da29d451989e9007e1a22061cda5010a219c224832d037a3c7c1ae87d102a62bec376814d127e09944f481eb078900ee5b9801d16d22de43068b77001e1344080860b00a226c45d78d3302520d3471b8a5f0c0e3f2c5eb86250d5637cc6dc8b711a3a2d9c6d38553010a00ec68e828f03e60b342e28c711db23c541968b6716e62ebc699819d022e12fc7aa8b77037a3c7c1ae8c330dda197c4f481770d1238242dd8c650645022e5b989b10baa0a0c1e4806f0d8a282c16440519e2a34745bb800f09a207cc14782cd1be600745b48b790c1a04041a68e37033a17146388117097e2dcc3058f550c0e3f2c6fe8db91e56022c073863f02562da45bb800f09a200745bc860d02020d3471b808b01ce240c3ed847d1f323cac78a8d1d03e60a3c1668df3033a17146388117097e2dcc3058f550c0e3f2c2fe85f517ae37f43128db91db22dc47d580d90aaa31940d6816d0bb63824197816907d20cb432a8051024e030a095cda5010a219c22480939f323b6419685570e062ddc23e8fab001e0fa42c586550125049e699837506f5039e7958f151a3a2ddc00784d103e60a3c1668df3033a17146388117097e2de43058f550c0e3f2c2fe85f517ae18346fe801d16d218946dc8ed916e22dcc5b38da701b215540428c6502da176c704832f065a030e7cc85570e0606f42c58f1f14b230cc419865f1e7e039c621408b803a2da45bb800f16f218340808b7314be182c30386ab16e20c5c23985d506c21f4c0778b2504ca1d2c04589bb05ae049a045c0c30a4e238c4bf808a82532dcc35587d301de2c945ae826513d20ef200ac23d002a318a045c04709ce10e4045412796ee17544de8a3102332b74085cb7716e20c5c2398a1308a6042c2738beb11be016c1be410b96ee139c22540ef96e62c944dc8bb681872dcc5b48b2514be030c52440d9881e154c141403b9be634746d382951bfa2d9c01d8b6881872edc295409796da218c47a86e9132d015e5b98a5f0eea015c4c3407b898a12dc02084b480bb297c5b486ab02aa16a45ee81c0806b05541dd87a504c900765bc8b77001e2dac2eb803516da0aec112801d014608cc3d781e10047028c5b8802308e601ec21a402396e22c84207847307620b0c1e4401d96d22de401a8b6d16e22dcc3558b7700ba18343058b3b1362297c00e85271416025a00ecb79006a2db45b5822516ee1f145bc8b7709122dcc01a8b6d16e201743058a5f1362183459d8d331eaa181c7e5800f0c523b646f986ab16d6089415d8e371e2a34741478db903e606846fe833118e2008c394832d003a12fc0de80e30dc61b9c78f835d03fe101a05fc90314be039202ecb7300ba2ebc52f89b116e21aac5b58b79006a2db41128b770bae12241e786891416025e5b582bb0bae028c35d831d01b101765bc8b6b006a2db41128b5480a73eac5bb8f9908fa017201ac03516e62dc45b48b7916ee2dac59089bd075e2e2c62986e913b211cc20780a30bae23d405885a9005e0aec0f0874d0446030a01acb7116e6025c52f89b10dd2014c5b388f916f22ddc5b585d7001e1f5c0778baf16862e2c4e8897d171e0f044bf8b690d5616a40588b29017e2f7413882bb074200d4244866918820f3c16c851301c903be0298b670fae2dcc04b8a5f13621ba447c8b7916ee2dac2eb800f0c1a11a45c78b3b077a0f045248a7714fa25fc4e8897d16d21aac2d480b116522f7413883a1006a02fc24486690a7631041a782d902e2144c33b80e500c62c7423f40bf96ce2dcc57a8b2501c9025e007833300a62d9c47c8b7316f22ddc5b585d70fae025c5b484890d5602fc1128a5f079e177c072868911c6144c57c8aef0c26168411b852d0856290205fcb6900a62d9c3eb80bf044e086205fcb7916ee12240cb809796f2014c5b3860b08ee18343eb800f066623e45bb8b6b0bae2dcc374842f087a126c23483a116d219a411b83bf07620c6a029cb4316f2) (ReplayFast.packedGroup 6 0x1d5404b8199028a02d45a88a591066140c1538b191dde0d1c022880305c2095c2828307110e22644a08d330b9e05e449286b1079212aa075cad516de04740e18173108226ac0c883f280c72d9c5b7815f037a020c5a28b3f16822d0c71b80631f3218844d88ec3009236e45b586251c12002c71b847b1b4a0b445b3863f056a0b342198c7106122dbc57d81cb16f210fc52d8f551be6200c58c8b771f5611f403485d51e2a03cc26b83cf0a0614e44aa8b1d0e06055c3aa80970336012c07540639db23b0c6d282d1009236e45b3863f056a0b342198c71166e2dac3128e0916de1f6c7958df310062c644538063023a05f2031cb6b0c4a38240248db91b4a0b445b3863f056a37cc4018b191d86002c23d82cd086631c41848f991eaa018c3818b771f5611f403487551e2a0402041c08316f22d0c3088b7101921b4424e822d01c22dda0e6c2430e12199a0b0cb6f105203d2041cb6b16ce2de45b88b7701061a0c2838726810706f43088b4315923e647aa8ec3009236e45b586251c12002c71b847b1b4a0b445b3863f056a0b342198c7106122dc476c816113622dbc0e58a5b0105066e76c8b711b7236941688b670c7e0ad471b8ec3048e229c0b68c35033611bc3b88d3281072dc45bb856716f2123c18b80690baa0dcc26b85bb183a050c27086f1093a0fdc12b80830d320fd20b0cb770ace11f47d58b79091e2dac3128e091d862dbc795872700d20dcc6f98507037e3c54401868309962c64022870302c1072e1378b66838b244c24041c18a7e1cf20dfc5070d062bc20decb7300d22dda0d9c0351909008661a802102d9069e064817b0ab1026e04d8d32833f2dbc4ba8a6503cd06761838db916ce369431f827d183d066e6dc8da504fa2d9c31f8b6b0c4a382432f8df31885064e28084f682c3140c3aa88a7106630d47998a590aca0582058c0b11715061e172854081bb037417241618ac6225c0b0418389f61122059ca59193e02ca093ca59024d05fe41985491e7e3d044528f33144a02ac0bf8c34824f0e54093417b85760c720bbc75514b22d4404b80b5028a05c60cc8b45021105b61c1826c82bb2d1430589c882ab12541d981dc82a72964066405d80ba2bf404240e78e060a9c073414f8c16183451985f113b1022e244808a829b08b41178282819b158c2bb8097019a04220a3cf99028d05263d185c8828f158c2bb8097033203360a280b5019a11f47d488968203140c080414389120f3a010c02100361cca017c02f0b1104f635283c881670e54059412b966e04a2077c755009603ba094c2a7023102ce3af80b281871c0c52c80c2824f327c3af80970212051405a81f681cf1d54419809714b2039c08440c396a215a406180b50b5d04663aa8101906603be04b80eb94b20664073cb51016a0512072c56d057a061a06ec30700be110a066cfc50b4d030e7e181a6816b3f0c2d340ad9d9e0c2a04bcfcb0749024e0ef8556810b0c9c2ab406f897e155a031c3270e7d0176193874080b3311c45d40578b762a8c2664053928a016200ac5fd0029014609e8b72807f0ed4037403b84222daa006c013001900265a08008806b0884632402595f2018a00ac2c5028100265878008801f003c00a8b770ef900761cf83d705e21284100800d07a601ba00ac00f16ee01a45b48b790c1a003c5bb8b6d02022dac374849b09122d3a008cfab1f3e3ebc7e283e10b1d003e5bb8b7909123c5468e8b77001e13440f9828f059a37cc00e8b6916f200ec01f834d1c6e06742e28c71022e12fc5b98a5f1bfa18943558db916e20c5c23985d51db200d431089b100a23e640298b671b4a18fc042886708920cb43a080571682314c02e8225045e08b400a8e0907f600440308547039603742138a130cbe3f2c1c58c33004a324c3e8815315f6197426480eb04c901765b48b6712061f6c5b989b114be1aac1e7859f16ba03940aa83f9140e280c400882b0f56147c3c6873080af2dcc01a86211e2a34745bb800f09a207cc14782cd1be600745b48b79007600fc1a68e37033a17146388117097e3b640298b670c7e36e46d280851bfa219c224832d0e821f6c0288f991362297c31286ab16e20c5c02b8225045e08b400a8e0907f600442a381cb01ba284c32f8fcb1866009464989750fdd015e5b48b67120627d45b989b10d562ddc5bc85d5079e2d740aa89e90f4a29d40cb84f880a700d40078b79003a2ddc5b4803b007e2dcc35585d516e2297c4d88553002a0f3c5ae89f113d22eec1a6808b0eda06b458a80e30526062453d4015845e08b400a405196d2007401a800f16f22ddc01d803f13ea2dcc4d88a5f0d562dc41b087d301de2c942938c4b16ce099447189e90aa61db4527822f045a097201fcb6d12321ba443f4035807634741478b77001e13440f982cd1be617146fe801d16d218946dc8b790baa3b645b88f1516e63eac795840f012e297c1a68e3718e2067408b84bf00ba2cfc5a08035003a2da45bb800f16f200ec04b834d16e6297c5b8840f0d560d843e980ef164a2d9c1328553007e2de400e8b690076025c0078b7116e60d845b3855316ee1f4c0778265164a1aac2ea89bd13760e0415f89a7067a0b5c11380b5177a0bec0498056806b3e64028847d16ce369431f8035010a219c22483e300a608941168e090506072c008865f01ba)))) (q (q (q (ReplayFast.packedGroup 6 0xb945b9805500b231c418480010fb62dbc4ba8afb15c2284c52d89b10d9234cc376847501ae12247d58ed916e2188478a8f5516d63824312819d1632140c453853901363e643818755012e04240a280b516a229640258c3500420dcc08f8763031617d405540e996de25d45b98a5b042a190457980fb031a288a014cb6f0dce197401440b39f56140c45385390e061d5404b8109028a02d45a88a59009630d41b98044813f27ec04f40af96e20214064409385fe024a055c88511dd026e3ed8b6f12ea2dcc52d8215022a10544db406796e200ac5b78001005e2dcc5b389b116d62bec4fa80670dce31fa049c367010d0236509808793fe0fd2041c08316cd021630380e909761b4203dca1315c100be5bb8068800300bc0008b4316ce018c5bc82a51359013e41988a7082e02ca000cb7916de00040178b67054a018c0278b7700d1013e5b9804f035a06c41e4807a809f2dcc5bb8af316ce296c4ba895b009e0214188867e80f72de45bb85d509120dac597833d045e0c5403d408596f217541b584a9098e076a017c02f02be2dba017cb7916de25d40008b0500c60214112808d00022d0c042806316ee00bc5b78b79044a0de424f80870af20dba046cb73164a296c4ad8429087e0eda042c00116de25d45b587d3010a01a45bb408596de2c145b98b2514b6256c1b240838cb6108a02bca5b09150006031805700022de411285d9165e0ed41d9808302be2dba041cb670f79018e3068b7880af2de40008225168a176459783b3076a2d0c0318b7116f200041128b450bb22cbc1d9839f06222d0c0de843f00ae020c0de800116f208945a285d9165e0c441cf8b6f087e0f3c02e4083834e05ec56580810da5018e5b3858303662dda02bcb6f14b625d457d8b4516f2176411283cf109e01243ed8b4300ae069c0bd80c905761d44369818505f20ce4040863300ca1f34340405796de296c4ba8afb109e015c3ed86b705560544600823f159a06dc3dd81cc80bb296c35586dd0cba240c0f881c080af2dbc52d8971129e10a2010c47d1f3201a46f98f151886140c32f853902da1c0c077401b815e02ac4aa8c5d160e0c4407a400181062d0c71b8b4516de25d45b586251c1206f47cc8ec31eaa01246dc8ed9000226c4310803705ca10cc638801b1f5600845bb806880433c5402b8a15009221d459b8db9001638dc23d8309183e2c64453850300ba1c0c3aa80970332051405a8b5114b2012c1dc802080af36e402a815f1b4d0156126827c80373b0c0248db916d61894704800b01062d0c71b847b16de25d400081bd136200dc172843318e20c240318ed913622dc45a18e37168a2dac3128e0916de296c7cc8f5516ee11f45bc84891f563b0c59b862116de01a46f98f1510062c64453850300ba1c0c3aa80970332051405a8b5114b2012c61a816b003601143e384d702de141402b403781360c1a00bc89103d202ba000c0631db22dc476180491b722dac3128e090016020c5a18e3708f62de45a28b6f037a296c7cc8f551e56005c0ba88751be60b6c0c08c7106122cdc0468a13187e2b3408f8b770292141c03486831e2a369c16882b510062c644538503010a1c0c01b8c4304fa34cc35b89250352032420786dd047e0afc02a80010eae1f242bc408d9db23b0c0418b431c6e01246dc8b4500c6005c6f982db030231c459b8b6b0c4a3824005847b06121ee443a81751e560a945bc8b6f037a296c7cc8f5516ee01a478a808d0fb61fdc3f687f51b4e0afc16882b510062c644538503010a1c0c01b8c4304fa34cc492829b0dba08c43ab8054811b01a478a8b7909123b647618b37009236e4312800b08f60c243dc887502ea3e647aa80931b4e0b4415a88031632229c28180850e0600dc621827d1a66249404686dd03a21db43a982308127057c5b740379d863b644538b7116de197c0108f330a9229640a385650122229412c8c0c802f3cac76c8b711d8601246dc8b6b0c4a38240058083168638dc23d8b79168a06f47cc8b6f1eaa005c509811f16ee3eac2828af108fa01a40228df31e2a1ca416d84cb03021c0c638812a802f3cac0318ed916e23b0c0248db916d61894704800b01062d0c71b847b16f22d0459f8b4516de25d40de8f991eaa03ac2648da716ee3eac23e831700d237cc78a82db030231c41848b3702021fdc3f687f5158e024c0b281c309961c0c3aa80970332051405a8b5114b220cc1538503008a00dc0b48017190904067618b371b721894005847b06123c545bc85d508fa12245b7897509923cac52d8f991eaa2b8c576815709961c0c0808755012e06640a280b516a2296441982a70a063bbc01b8985070204a20abcaf1128205ca094c3cf0375024e15f8f1505a22dbc4ba862514b63e647618f551b720d1c0b082a712aa253c04980af047e1c0c15a86b7100634cc58c827d114e310c0bf8c350cbe2964799827905ea051a08ecf99068e285409441019e2a369c1688f2b16f23b0c5b78db9068e0a9c4198a59028e15947998c35114e2c6401b8803141a0ad42dd8dcb1b9a02bc5ad8859142e15ca075cf2b00c63b645b88ec3009236e45b586251c12002c0418b431c6e11ec5bc8b41167e2d145b781bd14b63e647aa84a31be60b6c0c08c7106122cdc5bb8fab08fa0c5c03485d51e2a04042518af1128203aa080c4cb0e06) (ReplayFast.packedGroup 6 0x18a40178b73004a38dc7cc8489003200a463881811be60b6a014ced91e563c545b98b791eaa0bbc08b832d07c601bc381883314b203342b28f33186a229c7628975005100663ed8f3f1e8206fc5128a1f08a6250445e81c51082210c032892709aa04e41314017802e0d845b9401796f22ddc2ea8b71062e103c7048ed91e560004314802f00921f6c3128f1516e638dc7aa8db91f3212240aa847d010e37cc6d282db05a2060414b81b518e21ca419683e300de1c0c0488ec512ea2bec0148021002e34cc49286b70556006422987cd159a3eac28381bf03120544341811d02b2058c354822702860342048cb79091217543ed863f0c4a3c545b98db9114e30d4799855d14b2051c2b280911e7e3d040df86f3144a287c229894104f222f432f80270219006649287db1eaa275c0e18fab0231005e6f98f2b0c7e3c545b98db904fa310c32f8c3d186a00647998a59002e051a046cb7902aa021c6f98da503fa200a043c0c90aa61eca041cf9908fa3cac78a8f55065a229c037801900f31c0c0bb40199e563c545b988330a92006431c40678176100a022cb73136202fa017c00116e22ddc0174035881e313a017cb790c0e052c0e381c907922de40aa848f0c0e17540a581c90679005e2b2815f038500165bc85d50b76050c1b583b309e900060228b77002e2d9c01a8b7916e200141388b6f12ea00bc5b98a5b0002011c1fe879b1641011e5bc8b770bae122411282ff057611cc051817b16120d9c09d86d3064604e404385f50b5a18aa00bc04516f22ddc2448b710cd2001413880170fe22dbc0178b7300022bec07e8a13024a011c15d83d5014604c2023c8f312ea296c37b86c90556251c4dc8b28808b00141a68b6a802f2dc40158b6b069a0012008cb6f0fc203ca002cb79000a005c008831116e22ddc590403781920302008cb6f002225d400280170bb200bc5b98a5b0002101c06b86c908ea2c2415d8137026a2dc405e801b16ce01dc2078b7680371f6c57d843f011a2b82008c00500562dc2002cb7916de00444ba8ec31c6e01246dc8b6b0c4a3824005847b002e00bc78a8b7300023d5403c8011005e2dcc03389bb13720b5c1888b7116de25d400080051f3209cc56e8b771426175418b8c890cf900160248db9000200bc71b801700222dc4033831116e626ec4dc82d7008a369c1688ec316d61894704800b08f63cac5b78f551be60b6c0c08c71061200147618e37009236e45b586251c12002c23d8df305b606046388309000200bc00b801116e2019c1888b73137626e416b80451b4e0b447958b6f1eaa21d450a82b51db22ddc7d584890baa011c362827d0b7634cc0d486ab0ade0afa002ced916ee3eac24485d508fa0c5c36285bb006e2c644018307056a34cc23c81a90d56001400d8c010c5d01e65b38da50c7e026c16882b516e23b647cc82e5086631c41848b37005100de78a8503006e01bc061404596de25d47618b6b0c4a3824005847b1e2a2dcc7aa809b15f610fc76c8f9916ee2b842ea8a1308a60dcc28386831be6011416d8729030201e4014406796e22dbc00889751d8638dc0248db916d61894704800b08f6005c795802f16e6296c78a80011eaa31fc36480e91a663e6418380dd086631c41848ed9166e00a46d3827d16ee3eac23e8df3008d00de78a8503114e00da023cf1516e6200c58c8503114e01bc3818755012e04240a280b516a22964419817f006e22940ba8258806f3c545b988330a9216940e140299e561f6c57d843f16ee3eac57085d508fa284c22983730a0e06fc34184cb008a039a008cb770022181c0148471045a08bc0708b7080532dbc4ba8b77002200bc5b98a5b0002035c0428b708023005c5bb85d5093238dc0248b6b16ce181c0178f1516e60004008831107021b3411388ab033d00465b7897514b63d543648d331db22ddc23e8fab16d618945b38da505a20a5c7048df310062c64761863f1b7209f4621865f02da0b942198c710a063cac799855d001611ec184806f14b20e543aa8b6f15f6072c0af8fab1e563b0c5b781c30aca327c008838d0de62dc413c824f0e4e02a40224017802e2de2010cb670cb6212c4138082802f2ddc5b78001005e2dcc5b889b11c6e296c0248021054a02bc4ba86ed01ae1b2423a8a7d0912005c2eb82ff06ce0aec4d68669010e14ec12083ef14262f9c19087f703122b8457d8aed15ee011c17d82e701ea01dc2f280a112ae01941e681e51081005e0248001005e2dbc5b989b118fe03a47cc8ec31b7225d401b818708f6296c36482e516ee11f424486ed08ea035c7d58ed916e2188478a8f5516d63824219862518e20c2400b8b6f16e626c44ba86ed14fa29dc63f87db15f615ec5708b0d00ce06ac0e7802880cf2dcc1338b6b106a027a00bcda700aa005c0ba88750f72307c58c8503114e14e43818755012e04240a280b516a2296402589fb186a27f412c8a7b11dd005e6dc8b731b4e01544d88975006e061c23d82e5086631c41848b6b0c4a382452d8c7f0dda3b645b886211e2a3d540338b73183e224400b86ab0e0a0f6435a880a80cf2c64059804105f627a407a402196ee2dbc000802f16e62dc44d88e3714b62d9c03389750dda1f6c57d84890d9211d45708a130042175c049402196ee00bc5b3847d1d8601246dc8da505a218fc15a818708f6)) (q (ReplayFast.packedGroup 6 0xf401285f50bfa055471b8f551b72159479f8f4110ba287c37e805f1c1638dc6dc802718e21e046f982da804f1ca45bc85f50bfa2dac2ec8f2b00ba2dcc79f8f41143e289445e87db16f22dac11280270312015c14e82c700b1017e6d282d1052e0b944a68c7100ba017a039c06b0a0631c40d082b505a200fc6d2406f96ce165c29b803e80d73ccc7cc806f0aba1c0c0a9403f96d6176411282bb01461ebc239803f0496007c1da806680bf2dcc79f8f41143e289445e87db16f22dac112802703121cda02ec00709122dda02cc83f0cda2ddc7d5808280af2dac112827b07a2160a029c0630dba297c5bc822512ea2bec21f82ab18fe1e6c0ae815b0af607b45bb84ef039e2e4a027cb7900162dac4d6402996e610fc0af83cf00b9001e7cc8f1516e62c34587845316ee3eac27f847d000e00a201bcb790016000401b8b708097382c5b58db916ce36940ce827d03f500de5b585d9044a1ebc05182bb0e6e032423980370262012c1ea8497010201fc0698457069d012e5b585d9044a05ec1e48036807f032415d80bd00ed00a67aa8729065a01bc4198078801b015c5b9400b80022de40058b73005226c40648b670aaa165c026804b17ae2ddc5b8855307920a0c0d7803f001a16ec50582d514c225143b0805305f6143a025c00100162d9c5bb804f16e100a60008b790016165c5b38b7701b22dc200bcf550a72012c03c400b80160d845b9400b96e6005c0008b71001600a45d78b790bea004a00cc9750dda110400d401396f22ddc24480c902aa006400980468053002c15d8b79044a3e645b980170c4203240008b710c52012431f8f15005e38dc7aa8db90ea206146d28df305a2015416d829700b206e40c18c7102262ddc7d5847d00523b1428185390e061d5404b8199028a02d45a88a59009630d476c88a680531f6c5b98afb14b6008434d811a80173e645b980170c4200045b88629009218fc3128f15005e38dc6dc8e09001636941688055052e06d460f82e516320bac140811316ee3eac23e806b0cbe37cc621400b801638245b98017005e01240008b710c52189471b8db90aa62ddc5d78d331db2017c18380dd036a06043948c711f5600a458c8df3100500a65bc8b731db21aac52f847d00c63e644d886210c523c547aa832d0a721c0c3aa809702e2051405a8b5114b2012c61a808b114e0954762814f005227a427e406b9eaa02b415385390e061d5404b8171028a02d45a88a59009630d476c8c3c801701246dc86251c12002c7cc8b73002e18840008b710c5200bc31f8f151c6e3d545bb847d1be60b6c0c08c7105de013c6d282d100aa0a5c0c18c430226197c7d580ad054e14e43818755012e06640a280b516a229640258c351db230f2027cb79091205542a98087029a004c1e5402993ea297c132843a802f2dcc1b0801680332ddc00a8473019205ec584823d05a6118a00bc6251c6e005c58c8ed916e211cc79580c9000218a4024863f1e2a2dcc0178b791eaa36e47cc81550032018c5eb806b05761764051801f16ee3eac3348b2108fa00a449782e5030e01cc18880490fb636e402786b714be024c542407380b231c4177811709961c0c3aa809702e2051405a8b5114b220cc1538b371d8a25d452d801b0f360bfa035cb7916e62dc43128e37002e2c6400c8063000201247048b77005237cc401404f857603246998b0904fa369407c800d00ed00a631f8db9060e0ad469982d10dba1adc6d280d904aa29d410b401988e603245bc80010032382411282bb0bb2028c22e89ad165e007c1da80ff026601841418a2d16ee0204231843500e614ea00cc0490c7e2de40008db916ee103c04640179db22dc423980c9000218a40178b73004a012431f8f151c6e2de47aa8db9002e0aec05e85d900521f4c5bb8fab002a103c18b8b2100ee3694168829705ca013c03185f501361664762803d114e1ca461a80190a0631c402c827d1a66026409140199e563ccc78a8b7300de157409380190ac9013e0248db9002e0aec0648b7916e202f4017802916ee103c03b8da505a20a5c1728b210622028c23984351f562bd43d88b73164a089476c8f2b000218a43ed8f151c6e3d544d68185037208d46f9806b0f5a20b439485c50aea22f40e184cb18e229341968ec5009d00a65bc80170bb22dc405e82bb08e603240008629005e2dcc01280490fb618fc71b8db91f32024403185fd0bea2ddc20783171642122403b80191b4a0b4414b82e5030e00a4638805904fa34cc52f81670d6e024e3cd875b12fa25ec53a8151159e1602048cf99002e028c5bc85d9044a3b645b884731e5603240008629005e2dcc01280490fb63c5471b8f551b721d444d68b2f1b4a0aa46f9831105a20b6c14b81b90b8a1ca4638832d00de1c0c5bb8015062e10d42448143003220cc52c81470aca3ccc61a88a71d8a2bec4408a4d089e0ce200bc02f009202447d58b79002e17d40318b770baa2dc418b80151db211cc79580c9000218a45b980251e2a38dc7aa8db90912006404f8af516e62c9403187db0002104c049810a813f3b1401e88a70e5230d42658f330aca049c419850318e206046f982da81372bd45b98b2500c617543ed80010912104c085809386221aac3ce409196f2005c2fa806316ee17545b88317002a01246dc86251c12002c23980c90002) (ReplayFast.packedGroup 6 0x31ec01a80b9097a12cc261803911310016001804916ee00545b980090fe22de45b8800b000200844ba8a5b003200545b9800100162dc45bc8003003a01240108a5b12ea2ddc24480090fe213b463d821b06d6065c002822d045e201c008800d003e313a00cc70b08ce0c5c2ea801907fe10241168807014a1f2463d803505f603d45128a1f06d6090c0ca801080431c2c5b7401d96ee2de42eb800300121fc4244852d0afd00565b88b7700022de400a880703490056000839b16e100265bc800116e2002c001891f12322dac3f888d9058e236c469852f022231ec15288a9035a0f74236823905fe03545bb86690bae039424483f5048223142b088e1013a146405b83048007000406a8b7116f20ebc00e880707362dcc3858b6f08ce002c1528b77010a0c5c24485d500120d6447583ff014a00843e480150fb61fdc3fa87ed057e0dac2dd855b000614ec08f889900da00cc12084bd011d005600e8b7900922ddc2ea8001075e2dc418b8021091203540058807059e11140888015003a2de40248b770baa00041d78b7108ce0c5c00483ff014a00843e488eb06b2122406a8807059e116c1cd8225044e1c2c5b7802306d616ec01280510485005663d801509ea0dac5da8011062601942b0862b05662fa2012cb7316d60564455890f03120bec02082508047000c336853b08a631e2010c00116ee2de41d785d516e20024475846706b2122418b80d50016007440382cf088a116c1cd8b73044a2dac1178111054a012416386e5124a30dc03b81410fee06c418288c905f60dac5da8005062612cc4878a130ac218ac44c892d17d2019402d88410482166c053400996f22ddc244800101aa2dc41d7801d100e0b3c222800b02220a945da80090fee0fbc43d8885004100265b88b7900021c2c5b7801d100e0e6c06a83af059e116c0248b770012203c5b989b106d616ec26b822f045a25d40058c7b189e007c00840218c56047a00fc2fb032900465bb85d509120c5c117822d09ea313c18984b3142631e2004cb7116f2000406a801d044a2dac004880707362dcc4d88489075e0b3c22d822f044e1c2c5b7897500160a9416386e5122630dc03b81b111920bec07a8a0713e227cc35c88b5002200145768af707bd00760008b7916ee0066244819680272dbc226804d06662dea005cb670016057c5bc8b6f00021c2c5b8400b96e200045bb801300322de44ba870b003a2dcc2ea83af16ce2bec18b84670fb6296c654836b044e201c2dd88ab0672002c4aa8a3d072e1d9c29a807b06fd007600080d50736201c1a4801c80332dc40008b6f0e162de2009cb6b0002036a005cb6f00421ffa000c00116ee01a2003c08904790006003801316860a340008b73000e004c5b88b7716f2002c5b386f7003e2d0c00c897d12f62ca446b4019821e11d453f831702aa03b410f82491391002e5b9800700261bdc5a188c110da29d400540138002007c5bc801900262dc200fcb6b069a001a00cc45f0aa217d404a4007800e1622005c6dd09222722003c00b16ce00645b98007164a1f6c57a804480172dcc00c8baf001603241528b7916d60aec1f78b71035a011a00ccb7900162dac2ec822500020aec05187af04962ddc0f08022800f2dcc0038baf0032002c5b382a500022de45b58225127a17d45b88b6b002500665b98007175e00640058e37009234cc00f804a80332dcc0038baf16f2002c5b585d9000e089406487370032018c597845d076a0fdc1d98081005a1bba00ccb7900162dac2ec80c91c6e00946d282d100920a5c1988db905ca253431f8007005e2dcc02a8e0b183e0a0408986211f323c540008b710c520bfc00c8ec50a063b644538c35002d00965b98007175e007a00bcb771f5611f400b401f854a2de40058b6b0bb2001c1128b73005e000406482bb0f5e24f41f78063035a06c45b880a30576032402685d902aa0bfc09880190d9e0ec41ea80f70189001e5bc800b0002009c003803716f2002c5b585d9044a382c71b80490fb600940318b7100520a945d982691b4a37cc16882970e6e028c3d7847310060624125801f1632019c12d8167109619b43ae88448053002c5bc8b6b0bb2089400080c90e6e0aec05187af07de092c040802316ed009e5b3859716e2055429b803e804b01245bc800b16d617641128e0b1c6e00045978311004a0a945d98da51be60b4414b87370f5e1174401808116320f241cc8043006200a408389990f4100965bc8b6b1359001e01b8b7900162dac7958e0b1e2a2dcc0178e3700023d540248db90d562dc476c8629004e242c15282a90546041c0828b671b4a37cc31f82d105b60ad401d833118e21ca4196803d00c617f40298ec5114e30d4799806b0aca001c20d897f070e1e82003cb731e7e3d0450f885d0dfa240c0128b790bea17f403185d91db21b743558a5f0b9a1b24248815d138e1e946f9863705b6073c3c08a9918e2001a01ec027020603fc078800116f2002c5b5822516e2055439b82bb014611cc22e813301020184367402780022de40058b7102aa01bc0648f15000200bc5b98b7900162dac01b8b710c523b6402486ab009e240c0298ec5114e30d401e87290c7e018c7958e371eaa36e40398f2b1e2a00040178b7316f2002c5b585d9006e2dc43148ed900921aac027890300a63b144538c351e66))) (q (q (ReplayFast.packedGroup 4 0xebc004400b8bae26cc114800116da038c4d985e905c500260008b6d0fe200245b5886304310026005800116da2dbc5bb8b71164226c4004833301610026004800116da2ddc0908b7916e2002c59089b10d4602c43348b6f0aaa013409683d516ee113410d846d0196004c08885fb00321e84228813f070a0d8c0c94009801a3c540008e3516ee2db428a8db9002a048469980dd060e0c0c6388ec51b4a09f46f98b670c7e060c2818b6f00e20c240058b7116421884314801d10d621b453a80111f3200240068b7100162ddc590801d0d46089c27785bb08da028c45185be8013002400b401d80022db43f8821880332dbc22680cb031e0d5a00acb7116ee2c840008b6d001626c45b78b7116f202c4302821a801b2ddc00682270d7d00465b687f116862b745b38af50a9e101437f881b05c500365b8800116da2ddc47a800116da1fc45b78b7905d2033c1ad800780022db448c82c70146000c003400b96e62de40678b7116de11645bb82e900ea19a435f83b104521e141fd8418801330d476c88a6800700045b68061018e1a72000c0010006182c5bc400596ee1784187840100da13da001c00116f20ebc0018b43002a2dcc0048b7916e2002c152800116ee00745b58863000a28fc4d887bf08ce17541ac848906d62cbc1168807050a) (ReplayFast.packedGroup 3 0x2db45a187f105c61bfc2ec801b0ed210940d18b28800b00141ea8241025e109403080f5068604f2008c00116da003400880091686000c4d88a5b0a7a1fc4158801300021ba45b6401394a60b8c53e8a7712221aac03e401196e200045b680091686000c4d8812116ee19a40088b770bae16d40008b6d16860c641d386e909361042008c9090dda038c23a896d0bae0e7c1f5830c80072dcc001839f16e22c845bb400380022db400483a316e600045b68b430fe20c645b8801105c62d3c06f80030f09004600086e916d900365b8802a80132de40008b6d001a002418880b1002100160698004802300241cf8b72801b)) (q (ReplayFast.packedGroup 1 0x2db4001834d16d5000e0008b6d001a04840088b7108e602f405185d900062d0c00487f116ee0cdc2078b21001610d4003831112da0c64334800512ea) (ReplayFast.packedGroup 0 0x2da45bc800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008004000000080002000000000000020008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008004000000080002000000000000020008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008004000000080002000000000000020008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 101, 157, 175, 206, 219, 230, 235, 242] 0x4084008004000000080002000000000000020008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

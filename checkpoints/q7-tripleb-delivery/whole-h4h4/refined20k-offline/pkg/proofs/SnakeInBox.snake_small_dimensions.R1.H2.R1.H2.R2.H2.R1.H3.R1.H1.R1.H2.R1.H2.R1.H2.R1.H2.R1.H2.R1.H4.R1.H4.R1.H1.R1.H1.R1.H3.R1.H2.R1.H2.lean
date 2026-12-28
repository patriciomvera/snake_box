import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d232463889)) (.fork (leaf 0xd219c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622b4558a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12681c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129822))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x720dc1a833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a859)) (.fork (leaf 0x104a07) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c634c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2c45688d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19a2444688b) (leaf 0x130830))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b899) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18c7112ae)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d636c6588b)) (.fork (leaf 0x104169) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x107151) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5602c)) (.fork (leaf 0x1e22c456891) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc35867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x20230440841)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108a0f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1c23746d89d)) (.fork (leaf 0x15626c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x188f0a2ac)) (leaf 0x1822f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc31833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b875) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce39471863)) (.fork (leaf 0x13625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x6604c)) (.fork (leaf 0x16e2d459893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8d9)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xce18c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2b4558a5) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61bc3582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a452889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220438861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722d44c839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xf61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1da2c45688d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2ec598ab) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1578fe)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1d1)) (.fork (leaf 0xf61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d21a433829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xe619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e42c839) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xba14426845) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61d439853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1d62ec5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a23344684d)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1922a444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1762d4598a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c62cc51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11018f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2981b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a232462889)) (.fork (leaf 0xde19c31847) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d857) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622a452889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x2022043c861) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0xee19c2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c470881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722d454839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11d80a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d638c658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x114197) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2f4588ad) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45b839) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18ff1862e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e29c4b837) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x5702e)) (.fork (leaf 0x1622b448831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437851) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0xee1bc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1962ac45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x15787e)) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c678c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2ec598ab) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234467851)) (.fork (leaf 0x1e61d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842e851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b44682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1822844f899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4c839) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62ec558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3446684d)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433863) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10d18f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762cc5589b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1887092ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc31853) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22e44c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2b44682d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc54839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59833) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023f4768dd)) (.fork (leaf 0x1622b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ec35863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa25449815) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a824))) (.fork (.fork (leaf 0xda14426845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x10f18d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61dc39853) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101d9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842c851) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc33857) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x10f195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b635469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1101f7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c31847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x11318f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12965b789d50cf61aaa251c34b068a0a5a250cb7302ce13ec1b6447d86aa11f224fcb0f15e512760ec8b7289370c145698b2916ad12664818c3f120d125e5178a3105311256489890d0541124e3578b6e8923156c29d4485930a12021e1c9cd138a2e2a1e0c3c107860a5a240c989054111fe3598b6e88fb0d3c14b447b822e046414e447197d61e72235c55d0a7511a649889350531119e29d8463877a0eec14b424196f625a4120896c872724bc1c9439187220e5c14e4461a066410a1b7c36f1d0d117e1b78e8488bb0dbc741445b86de3a0222cc36f1cfd0c8e1918d9888af0c8c6cb445586463652225c3231b2511261918d9086670ccc6c544438666362221ec3331b0d10ee1998d8488730ccc6c14339867235b2219c3391ad510be19c8d68880b0ce46b343ef867235921f0c1771ab90f7e1ac8d0687bb0d6468243db86b2340a1ecc3591a010f5619a8ce4867b0cf466a43d3867a334a19fc33f198d0d6e19f8cc4866332dc1ad833119510f461ad8ca4879f2da431e43cd96da17e21e3cb690bd50f165b485e6865b2dac196431196ce0c42040cb6701010ec64dc8c4913790ebe596887d14c10e7604b839b889a04221cac947072727c44db4387876e0a5a052c0a5052d0dd615e862d127a188a1b9ce9b10fe3a721b7ce7b05ae39f21b6c1d516e500960848025021d0dae5bc837d00ba0e121b3cacd14d50d0666e8cdf067718e45bd43399ac20b146b143339afe36040b4cb7302d22dd438d432b9ade2f346b843239b1a0bc46c7431d8cfa2dda184cd4d1a9634845e38d2281eb03d469b417782ee351c69b831502ee0d0c1ac8d47061233dc6838d1902ee0d6419a8d47061235246978d311a42348c68a8d0506ce33d218acd0b17863432184cd3719da2ecc677417786d605dc1ac8d09068633ec1a08ceb067a336c191831d06560ccc19c83150612410481f8c6a86130c2463c4315862a321a19cc33919210cce1998c9e86570cac657431d863a32fa191c33b199905de1ac8343066a0cf419f8d1d1a3e342c6868d0719ee33e46768ce719aa331c1b683310646329c6548ca3192e05dc64a436d996e03f4658436b86b20d0c19a8d331a6a348469183611a32341c67c836799ca33745d68cde86c3348c6908d0b177a34321adc35b19260a9464a435b8646325a1acccfd05ca33fa1a1c335068233a219ac34306b20cd41988323197232ec6598ca71952328c64b817519290d6619f8cc886870cf466b434186820cfc19d8cca86830cf466c433f99820b74661433d999e0af4668433b863a0cd465e431d86560c74656432b86660cac64e433386720ccc647433986720cec81f903d18d10cee1848c7686730c546424335863a0cc4655431d86560c7464d432b86660cac646433386660cd481e903b18cd0cd61848c7486670c546414331863a0c8c64c431d86560c74645432b86560cc481d903918c90cc61848c7286570c546404323863a3224191832b206e40d4630432b861231ba191c31518f90c7618e8323207240dc6314323861231c218ecc7f062b2dac63d430996ce31b2182c009181e002a181c009181a002a17ec0091816002a17dc0091812002a17bc0091806002a17ac00917e2002a179c0051736001a178c0051732001a172c005172e001a16ec005172a001a16bc0011726000a162c0011722000a15ec001171e000a152c001171a000a150cb6d16d22e1a14ecb6b16ce2e1214ccb6916da2e0a14bcb6716d62e02149c00b16b20022147cb5300150a165a7800a85072d1c005427f9686002a13ecad70015098e505800a84c328240054253940e002a125ca05001509264468006848b222c00342439112001a120c885000d08fe4418006847b21440014231909e000a116c84d0005089642480028443210400541f98e4e001a0f9c721000d07be37e800283c31bdc00141cf8dea000a0e6c665000d072e33080068393196400341c38cae001a0ddc621000506e630d80028353184400341a78c1a001a0d2c609000d068e3038006831b181400341818c06001a0bfc601000d05f62e3800282f7171400141798b86000a0bbc5c1000505d62df800282e7001c2de800482e3001c2dd800482df001c2dc800482d7001c2db800482cb001c2da800482bf001c2d9800482b3000c2d8800082af000c2d78000828b000c2d680008287000c2d58000827f000c2d480008277000c2d380008273167c00441378ada002209ac569001104ce28580088263117c004412f88ba0022096c45b001104ae22b8008824b0cfc002411586760012083c3390009041619a800482070ccc00241018662001207cc3090001038617e800081bf0bec00040d585ee0022069c17b000902b60bb8004815705d400240a982e20012053c16f000902960a18000814704fc00040a1826e000204fc0ad000902760558004813702a40024073814e0012038c0a3000901b6050800480d7027c0024069813a0012033c09b00090196039800080c701c4000406180da001202fc06b00090176033800480b70194002404b80c60012014c0610009009e02f8004804b0174002402380b60012010c0290001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f0005) (q (ReplayFast.packedGroup 6 0x99c5ba42f985ea0be2136c26d16e91d4e1c28b7887070e0c5bc475186fe2de23a7c75f16e11d264628b788e8f0c0c5a8474591922de23a1caf916fd1d061828b568e7f2bc45bf473790162dda394cafb16fd1c9e57b8b7e8e4b2bcc5bf453d8a7a2dfa391c2bd0c451c864038b768bcb200c5bb4045860a1682021c04500862de42f28b708dc710bc18a8d551a9a352c1ed83151aaa0c246a58d4d1aae1b6469b8d3b1a4e0cfc685831d1a190f6e08f8b6e862b1b8c1ed8d37062a1c8c3718721067e34a468783d90c9e0d041e9835b0cfe0f446508ba119451c8e3718b6f1a46349c390833e862b34846938315067d1c8668580b91a1906b60d68b708e37273c33d83b08e23033406482968dfb2dbc40c863709251bee4db8c4513791bde5b9815b03c6077a040cb6f0676020237ac2e900a20422379cb6f016e047407446f1931e265c5c546eb80be0a72374caa1188e2a6233fc67f19690f6e1ed8d3e8cc3198480346e58cc24012371c3db1a810d061a08ce08c9f193c67846e196f200fc030837e8dbf2dd404b82e90cb11b764638b788db73f845678fe28daf3bbc1cc8ef08dab388c3e68e248d973d044c58f428d7b388c3e98e248d670bbc22886cd02151ac646688cb157e178c5b8804316dd041e5bc837d020e0dfa352ce6105de397a351ce311c66388c7128e1717da383a350ceef122a3bc234fc99117151a663dc8b7487030e045bc469796de039c5db80e48d2b1a24401469196f2186e1c28b9f0701185e55886168bdb125430d82a083bb07745b945cd82c62dca248cb0716022e2a1f0c3c313790f76499893709222dfa1eacb6f01de2e7c075436189fe062426e43598bae23121a1cb4b0bd90bbe1778b72805f00bc5bf433996e2054c16481ac866b1cec39e829886670a942e6415382a61c445b8432396f2225455788cc82ef24f449c8298821b04345d8811281eb26ec62789b681e71a5434b80d786460ccc19e8d7d06720f741ea8177066a0d0c1ac8d5d1a96357c685836101e634346858d4d1a96337466f80d70d222dba079cce519f203d46858d4b01e633b207acd0719ea341468d8d2f01ea350a1eac3d51a2a0f841848d2a87bb0f8418483dd1a5e35140bb8d5e8d2f196c6d346959b7636e434a832b9b520cac6d54695867a35e422184570867196c6d2433d88661a541ed8d45067a0f7469846959ab60f6c69f8d371ab235345e48d4a87b70cf46968d2b06c20cfe1988d10867b0cc41ea8d1686630f6c34a8697067a0cfc33f83308d2f0d0467146958c9e33ca33fccb100b232ca33ece6d05ea39ba335cea905e63aaa334ceb711663ae2333cf7708a23dd2332c6651fb22b047eb466596f219947eb8ac31fb119965b88fd709de3f62330d0030a9a400232fd023060640921efd02b060a40b21eec3d51a360f7c327834319ed0f561ee865f06820f5232fc64f19e90d0666e834116de01fc66f465b9b362ddc39f8d9c8cb309945ba465789560a6445189b68cab2dcc0f3804d0939193e676809919dd18f66a58d4d0dda1b9c150463b9dd23bf477f86399dde3bc47718bfd1db518865bc889f13aa1754462461f85420b9414e461b90c2233230cc9dd13b22e2a30bcaa118962a6a30ac9430c56188a308ca49187a292a306c96716f5182e1d683a3053918265bc84ef06d5181e5ba85ad0c0b023c14e46039e823d0c4cc8b7a870f0ecc1c3426f84de2dd22a0c54116fd18061f1810507d117e650e8a1f053117c639b8b768a9b2c342a68b7e8bd71b4c15045bd96f209cc13a8279053a0e7c2de8b8883ff07f40ff82968bd311ec01e80e88bcf2c245098afa8bbb208c1668b708ba3040c14e45cb89be138c5c442db97120b6c139826a8b8f10b44e885c58d622dba2e1cb71031217065b8815103c606ca2dfc27502a209722decb7909be0e841c245bb83fe01d22dcc8a511560a6202cc05916e516de23a8473052d16d65bd8867139624ec58485b08b672dec4b68c3d12dd16c64b48b7a8b5f09d413645ad84ca09ac05485ab84ee0a722d4c6e90dd62e2a2d3ca7314de29b453882a10dc61b945c545a59f7629d47de45a3932a266c150406f85ba07dc099806e8b3f288454c459d84ae2eac12d459b93d627dc5c544f78aba13da2cac62b0d5512ae4a884aa8b272ddc39787951009164644c82988b03253c2c04585a012159c8054581913226e22bccb7710761e34404456f903e20122b6cbcf03b515ae3ec8b8a8ad328ac51482988acb375c6f6455f9c4609ec712455593f2270a29cc97116f5136e59184da8a67299461f8a688a5b1cbc294c7070dfd149e7f582fb1fd9148e17481128a3f3c4c794451d9f020bdc7c14513a01a144a28bc4650a7514565bb867b101113ae27590168a2713ac80a403394de29b45c5403196522c7c5c5402f8a8a2f9429d402d805a2dbc0188b7913aa00bc5b88033156e1444018850f8a1e2de2288c89d1189143e4338b7a8a1b2ca441f8b568a17298c62f8a668a1319a431145058402150227ccb7309fe127227bc2010a8d13c65bc88c51886230a275d01105fa404a270c7970f2a0a62262c94d0989136e5958b8a875f289c1d744cd912612b2262c94b0531077e0ef8b728977243c4888b8a89632dbc40f84a4895f219c5848a44895b251c4f889c08957253c14c44a985fa15ba253c53f16fd) (ReplayFast.packedGroup 6 0x1d924abc46f08da0a5a4aac1ab17a606b249bc1e303ce0a72496c445084916be04a807b0b5d185e39a861692532dc4164814d0359249e5bf8b0914361c92492c1490539248e01b81a10ebd24863408722923f0d8c1b28296921b272c5bd49079446289414c47cf89761f3c24a48fd944623ee43a87b091eb27444e589cf16f22dbc27380410ea108b611e822d14c123ce7a888f19e6a3c5c79048eb96f6272c2d848e99f363ec2327cf911eda193a472cf471eb1238e78e8f3691b33c7479848459dea3c2a1b9c3731dbd210e7658ede8cfb3b2c77246698cfa19a2420ce291c7d20fe7148e449073187c70948299bfa384a406cdfd1c3110e621c8dec875b0eb46e4480b9b5e3722404c3ad1b85201e6d78dc2900b1a944228f5a8d4b19ac4218f488cd711644208f3288b3116441f8f1e88b3112c41c8f0c889710143528ef6880b0dcc3358ee086e70dcc202844b08b23a421b9c3731d99101640284051052395a402c7f9101a39023fcc65b101638aa32dc61f1012385230fc61f100e37fa30fc439100a37ba16dcbe50a962dd42a482da887310e43fc8dd888730eb432d8dc4875b112421c8db087470eb448b891d0746187a296c2c5144a1e5429645ff95aa17fa435cb4d133d17f65a685fc8b1f2d2c49643138b1e0c4a041c58f01052136198886a86b70cc469d835b108f19946a944498662112432fc65f1a79198642386608a4f149c42648d7908e213246acfb91f8d23467db8fc6919f3e5c7d348cd9f2e3e92465cf650cfd232679f8f54918f3cf47aa48c59e7e3d4a461cf3d1ea523067898f2a917f3bac78048b59dda3c0244bceeb1e05223e7768f02911b117c76b436f9c960dba445ce4d06dd22267108e34910b387c71a48839c4238da440cdf51c1121ce6fb8e0a81e703cc6f2486f81e6378a435cd3b08910cc643583311a2521ae6878d2887bf406c1ef4861a0320f7a42bd01b203d214680c901e886710cc6e646e38866372a079c43301e6373a1e9c3d31b6510ce428843308ae110c3718853867a35ea428c3d31b6d213e1e98db487bf40741ef44eba01e13aa330cfff0cc121367fe86608dcb3fec37248499ff21b92293cfd50a4d211e7e985268fe73f443f947ef9f9e1fca357cfcd0fdd19fe7b986ae8ccf3dc433f451d9ede14743338f7a8a3b14747c348459e8a210e79788419e3620fe78488399de61a9676e866b86e63b2222fce9708bd117674a845c88b73a4c22d46699d1e112a1b9c4590cd219ac74683731d3d19ae3358eac8cd319a475d436f9cba0dba21ece5b087910ee72c843a8cfb395420244599052116433e8e530d4a398a33ec67d1ce120a671e880d9c4e202e70888099bf6201e6f588059baa1fe66e0865b887236b2224cd5106b510e6332865b07df112421c8d731a9e0fba32dc65b1b3d199669c865f9a1e34921a0cca306811186650834087bf11841ef865f20510f7e1ef903088c31184332865f204d19961ef902e8a4f149c7f486651fbd149e2938ff28fe71fcc7f386651fb91fce2938ff08fdf1fbc7f286651fb51fbe2938fee8d5f1abc3338f7e8d5f14747c5467f8cfe199c7be467f8a3a3e22327c64f0cce3de2327c51d1f09117e22f864f06e63a9a327c66b1d69117e3348ec288bb117422f83731d49117e3358eb288bb19a4760445b88b611741b98ea288bb19ac758445b8cd23afa225c44b08b60dcc750445b8cd63aba225c6691d790dbe1b7844b0d4a39aa225c67d1cf110f622f843d0d4a39a221ec67d1ced10ee22e843b0d4a399a21dc67d1ce9101622d84050d4a3992202c67d1ce50f4e1e984550dc60f666bb843c87a7196c6d1435b86b60f46225843b080a35d21adc65b1b410d061ec864f06820f4c1ad83d10cfd17862f085d180862dba2decf6b1ed20e164e88b7a86ff09dc2de430d85ae2de41c2836b0ba20c32025c04b16f2046402f812916de0dfc4e886ae8b5b16b45ba446796fe156423347e596fe15742334147858a06640b081468d3f3d047a186030d3d1f8e16b88a310ee214a3ecc2bd0c4e188a317c2bd0c5e188a03ac2bd00f601d2048c2bd0162024403a4615857a18523e9cb7b10d22c244b54529858a14a22ddc2bd012a01d22d7c2bd0b7516a62f38b7e8b4f2dd40ad85ae8b2b29b453785a90b4d14365b786730b29142615e850886cf0c142864327864a0c9c1b3435786a20d5c1ca43bf96fe0efc23547cd87d22fd41f547c18d161dfc1ba46ad87da2ec41f3454396de1ab460d847e836326e461289c0835f2dc40d78bcb036114fe5bf8543180214fa057c2e5015d1ef62a18b7e8a7714ec5bf45458a8a2dfa3ddc7c116e91ee63de8b748f6f1eec5ba47b585ea21123d8c2d710a50bee17d8ad885fb0bf45a4459785e6223a181c3030b2d03ae0758b6e8d571aac5b747ab8d5a2dba3d2c80916ed1e8e4028b768f3f25bc5bd479b92d62dea24dc9f709351c760b48b6d0e391e6616b830c8ca302645b686508ee325b45bd42f785ee283a3b7c8cd16f11dae4658b788ecb0b140a3472d85e21cb23b1c2bd00e903960728b6e81df03bc5b740e781ce2dba074c0e916dd03b60768b6e86fb0df45bc475f854a00aa0edc1db16e50dee1bd8b78836b06d45b8475d835e2dc20d5c1ab16e11d5e0d88b70836706cc5b84755858a1bfa134c26916e909ae1358b7484cf))) (q (q (ReplayFast.packedGroup 6 0x39401e8b6e97032ddc17782e9170228ea076c0ed007a0a72347cb0b16ee1e0440b82c50f462dcc3998a13184a12ac57e415582aa2dca077c67b0d1e30540774c258142051c17544b196de177c2584c1f942630765968afc98331e9417781de982b19ec08c8b6e981f054c3ab481d902e20743ae4c0d812e042a605c68d09552fd65fa8c09804a180414e4c03965a131457e4bf99db63be477d86a11d8e210a121c76f1556090c1504bf7965e1cfa5fac117011a043a5f8c0e700e203a2368c09707c517ae36885ea97d706b4055875c93e7139c4f94bdb93aa26ea5ebc255015a096208dc11b023a2e225e6c8a7167d19c65b7867109252f265a88448978f2de41bd8bfb07052cfe4fc8689136d232e1c284510802270236dc2f105410f4e2308dbf16e62dc46d58b3707a6371c6ed46618db619822dec5bd1195193e59f85bd0c9d1abe36d86ae8a3b16f428e484f88c2213a334cad90cd1116e56c845a8ff311841a087f91c89117656c845c911b2b6444646e388c21b8a5e1c46107a50eb61a08461075910ce230843288b30d0456c846108b23cc2202c46115b20d0420243738682118456c8372907311841a088388cb711841a0865a8cd70d0456c84610cd5112e1a0846115b2112c7854809868211844044bbd868211843fc8e3e887311841a08438889311841a0844886b711841a0835a8c3f11841a0861f1c312eee0798880976703cc43948d78db6235a293c6db0a4d1fce36d87f28fdf1b6c3f748cf967e233a466cb3f1199199e2de86668cff16f47b3867e97632cfc7c94bad967e3e525d0c6730cee0a625cfcb6f023200ec0774b9b852e0e1c192c32507c5016e0d6805b03652e662af8e30972f2a9c5568b8a972b0a844c7887114cd2e4e4f1874681d703b45ce80ea960321dc5804b919282250c14c4b8f89f6058c1b64b8d9dde0e8c7784a95952a1e8a5c3c9cf047d0fee711828d1c490fce1f983fb17112e161a68353052d2e0e5bf878d16621cfa5c0c78d16e914165bf855d0a09200e6a686d91a9515e65bb878d16ee15e441d8c2d10052df6509898f14952db61a084611b7e10e25b5ca1b0e512da64f889c296cf227c5b2c9cb13712d8e5b780e9175603b25b0c07d04ee09725afc4eb1092144c5ac4b5d866a2a62283c4ff0a0e2d5e44e886f955e2a8a079c46110de2d746de8b5b16ae03ca5aec6e301e52d6e59b8da8967f3e345168f8e88c335bc0a98d7086832cfc1a085e108c12cfe5b88b5b06822cfc5b785e308c12d6e5bc8461008e0d025acd02107bd2d5e1e984328d071a0c324872296ab266c3064b53965e289c57e4b519a9a047c6a546878d061a1c14c4b4f94362bf201ac0350ebd2aa65b786d30bb62aa460c87aa95532aa45b7423f8c6e16c2024c243047e1e6a016c02d00921d7a5a6c4fb09b92d2e5bc876b0ede178c56081ac8a1319242844b4995661d1a4f2c9e516f5022601c875e80ef022403b4b4796f2125415088630edd2bee57d876e810f021c03b4b459f5e3efa0f8cdd103e2374a5a1ce230fae38925a0cdbf100d21366ed8ddd166e36a4403435b909a0c241ad4b3f88c2010c1a04b3d9d9e3b8a3b6cdd10eda374a59bcdd103d6374a599cf4107fe3d0a595cf9d1f5d2c9e04b8108964321444304b0d9bf23802583c87f07d91f6e71187db1c49168e7a085a31e852c1655b8a9a839714e40e585b0960321643d84aff811602ba3e5c7c50f952bee60a876a95ef2de443383228f971f2c5c54aeb9e723d3a03bc0770ec52b667448a831d152b5e02a896a95ab21f4566890895a31f241504acf9c02385a564ca4503f22932562cb79155e2b0e4338aab8e92069c3b74aa98bb61b4c2e249b3955e28444d94a9f96f6219c58e85b095272dbc4ef85df15232dbc31b882b0d552a3e5bd82a1090a18d43cf4a8d8dbe2a2c0b48a6095172dd42b181670dbd246e0d481a70f55246648d8919171526ce4c789b2950f14ec2ae8b74950b02f40608296950721a45bd4a8195922a9c5514a7f96f2139c020837c94fb09a45e7826a94f7086c10c891e94f32aa45514a7796e2041c49b875c8fab2dfc2ae802e8f9f12543ea87ce94b72c245bf854d0a0928ee2f28c2d0f4928e6107820d123d28de32286d10d9d28c62ea833294472dd413a815b04dd28860c7829694332e2c0198ab91491283e22280b70849282e399872f053128262eb833292c30a5c0ff8a068b5f2dbc05e8960876f0edc05e85ae940f05340c18764940b2dd413b808f04d1280e5bd862d163a2782318c68916de2064368863113aa124a4fec1690e3209a2304c36b0c1227ce5618b7093d31c4449645298e5e14a24f0cb7b10ce23aa4eecb7b1396219c29c85b1148e072c4c749db96de18cc368849293b31a245b789cf0c661b4440f8492936729345258863135b1c3415049a3942a285c14c49a190b61ec22f6c5ed16f1267e42c87e292df28544b749978aba159c39f498f94e229cc150498b8c821f624c3c33b16dd260e17787a492ff2dc40f38977807e06ba137cb7504da2ed4137456d96e615b424e49718e6a2ac4552496f90ba1f8a175cb2f16e90b6616c82eb171120de41b88130e4125ae01a80c1030e1d7a4b4c3250f31259e5bf855d0a76086c10c829692c32dbc164807b01cd257e17785e492bb20dc40887a485ab0b543d2495b82c2) (ReplayFast.packedGroup 6 0x2932409c47b15fd16ae13a85aa8fbb2dbc02082c901c91bee3858a448dc32dfc2ad82010a7d1af64a2894905311a8e4a4864d0e45195e7118e250d7a1f745c5461b9c661a8c7068e168c1324ec5b245f196861f6c15045cd939e26e225ec657136d12ce25e84b30939160624b8c1c83ef0ff4254405d80ba017c07241f583ea07dc5c4452b81261d8a26ac0b101660a5a1bfc4351711028605085210a620dfc26a43e1820e0f8226ac7e716ee315c1758c7115bd0f86370829c87872eb47d0437f81422ddc298852b16e61f9c0a38b7518ae31c4175c93b16f50a3e40d8abb0e8d097e2c089b9113e1382117c63305410896346868b0531088603f88ea831f04245db810a829f2ddc34683e08293054c52140a1943608bc1628b770a4214bc0508c0b0d1a1a2c14c8149029d05563c68b3115f9053e45187b110ea21e435641498d1a0b14345829910ba2dea050c0a116de0b142c3822109562ddc38d8b7a81470fa45f983e681431f9c05081491506028c4ee41498fce088416284ab0a5614c417540a3829e291a050c1490fce0b142c38221095608bc5bb85710af6146429585210a6214bc5bd80a318f202843f382c50b0e08842558b770a4214c45bd815318e6292c42e8ab9157a138414c8afd14760bbc0aa8835051d055632c80990e46258c1d840a382aa167411280a30eca31a40b48c7116ea097c1f48b2d180629942e684e08147028c26a818f0785089616284ab02972dec34741498fce0b142c38221095608bc5bb852b0a4214c429784510df626dc4de88b3070a05245bd8a7f16e2052c11282eb96ee31c45ba89f2844b29fc5b882c502a6186c5258c730c1208944b1829d09c20a64391810315fa02641f38b2c831f1d9425e875306d60dfc5ba8c7082ab2d9c409414b96ee146429585311042055457e82eb102e052c3d185f10ec905265bb82c5044212ac3f3852b0a622a0c0c78c7116ea05244f9418f8b0e0b1411084ab0df62a0c4de8385136e22cc3f38c7316f22dc40c7804109ce041c14e86e1181e291a0a4c14913bb31cc5b842eb98920baa410c7810f1a2bb23f3cb0916f5173643d8b0684432dec584822f16ee14ac29085310a5e08843c083e10b9a2dc2110c143027608bc2c38b770a4214c429785190a56088411782c50b0e2ddc290852f0f1a2bbc59142218b9a2dc451d8a0b0f4608844108b7b12762bf462387e712762bf45bb8a3b05de02840a98237149609b455c828e8fcf27743f34c4796f624ec41085dd04420b1412a815314962ae41478b23988e2dd21f0c143027631dc5bb428f851e24ec59184db13d60f822e6c18f029a1d940b489dd128e2b9c2e68a6518c321fc35649dd8eca2bf44ee4c5b870a26e2623c13b175e22a44db8451188b025c1f4422f96ee14ac2908531045e1e345ba89f315bf028462549f3828e2dca30dcb7902a6291c525886913e6186a117c58716f624ec5bb8c4518c2161c5bd893b045e1a3e4e583b0845f31842c38b7b127608bc1e1c385076108be1178b7b078621a45bd8b7915c630921e1c3c30a6214ac28c8adf16f624ec2b8857b0fce2c245bc8b770eca055414e8a1318e200f45b38b75178e1674139813107521a3a622c71b16dd30965848a1318e52bb66248b748d1f04dc5c443c38b0e2ddc63085310a4214ac28c8adf16f22b8c51d82ef16f624ec2bd852f16120f0c25e87650d1e16745098c71026e2dd41398aec87872de45bb8c45078622cc1ab89b70d1e284c228859d18e2180412f8b7495db0fc42e54ae396e2063c6354adf98c214842988c7916f62c24050893b16ee28ec17783c3942631c45ba83c2845f08bc5768adf15c62dec49d8b4e930f206431b86aa845f31842c385190a5614c44c38b7b12762ddc29585210a6208bc26a8c250142316a612c93b16ee1d945b9814716ea1e34612422f96f624ec2958531045e31f45bb8c4698fb30945b94987930e31e60a68b70930f2dc40c7876516ee261c623c78d16ea311a4c3cb7b127631e44dc8b71031e1d9463e8987059a2a5c3d1498796f6095412d80a9161231bc3b8807f80fe261a63ecb7b16e2063c3b2893b16cd31ee5b884e718cd31e65b8818f139e272c5b78b7918d701042738928984b30946314b6796ee31d44eecc2516e508be2958531045e204e3b287e783322dca117cc6b18c2161c5bb85210a6208bc5748b2f14762dd417783c3812e1962117cb7b12762ddc0a6814b16122bf43cb84e114162dec49d8b6716f229bc536815316ee0f0c5bb8b7b12762c24638815305ba27745bc822f07610f0e14e8115024a0ec41c289cf0ea60e0c5b789f300861d3c3f3881309360f0a63bc81714161e8a117c385139e2dbc01e8269046e08bc34b4c758f022c3c57e4c6b96f631aa639ca47184e2932638c78d165e2bf2637c99b131e31b616e83f9053931ae42e893b0286055c48387e298d317343b24c67808206b2630cb7b12762ddc346868b092e31846238b7518cb1e345978c6396122bf2630cb7b12762ddc346868b092e14c42908c5b9612316c3c68c4a98b72bf45978c4b8dbe2dca624c14b04ea1672623c16116e5311608a81250c3530fe43d87b0987b2c2c57e4baf872a27c432bc8a90cad09a65ba826d175e09a20edcb7303b62e940ee4c39829a0b2412a4c2d8cf627544dc4c1591322682411c823103e)) (q (ReplayFast.packedGroup 6 0x2e6468c88090aca2d6c21c4d41907e10ea69fc9f91a7b229c07a4d3996fe2c2c64a4d35955e286c54d4d3399ce2de2698c09d00be2522697c8671a0d325e5bf893b192d2ece5e48eda8b0b16148048b3b201516162c28b748c372e646f98bb288ff387430d428d8926304c23f4289851a0a2414e4d2d83162dca5cccde7040637a23c7cb751c1e386c5cc420396ee1e3c1018b749a5704a4085476b96f2277c3b54d2987863eca451c8a311520a62692ca71149928860ca8a209a3f210433445e18bc2011c5b84d1d808e1aaa5dac3eb176a0fb2140ce230502389268dc151036d23ae2ae86de8893346422488ea9a33342c05c8d0c9a2f380c70b8c569a2b199c773489b9136228414c4d13852e344604a83e29a1f2abc5264d098efa1dfc14c444988920d6c401c8031a6d341e5bd89cb0a711dae2ea876a9a0b01fc3cd47558e761d52681c153148900a63858610804700a40118380991717142498c11008e0b340d64995884e322a36dc3f9132a1b6a305ceef0c163bc2680c43b1c5a390a650ceef19423bc267fc0b919fb0e1420583b0983b034c14e4b4b8d0e30722e8c76b1696174267dc09b053921d643a8b7a8a3b331c28e846115b20d043528f5e8877331c21d445f998e117a334ccc70cd110f6663843c9117331c445436f998e0dba202ccc708090dce66383728897331c2254ab98cde2ae267cc66f13aa270a67bc70d0bd51b6e36d829c999b2b046668b7899eb0c5c3cc4cf3944e33c65668aa287cf0fa41f3845110fe2422032c0cd00a21d7a031c06300ca1962677c3ed00da0f8a24fcb7f1276127a5acc20f077a024c03a48c99e423cec4648ba711a2235c2758b590a2621243f78fc31f660f0c6468f4f11e633b63658f2c961b38c430d86d5161933ae2ae871916e9133e2a084cf094d1dce6e887731ba533a6777891d1de1315e2af8e2c8607152c18144e989d22b045bc4a6394c2315c5314ce79396224c4e04ce59612307a12fc25f0f2a0892671c385139629fa670c13f02761a345d74cdf85e60a82078c07d01e133762708c1e902701f44094cdb82d214b2072c11700fa039266cc27904e62e22089c08b02250f565b7811707a90dfe21b837e99af1c643aa4cd5866a2dda669c68b06692d4e3bd8b5299a3036c06c8382999f229c1c94ccd89de2ac45b84ccb812e11141f14cc996fe286c6014cc79ca20b347274433886633166df8dc699873c1c7828b66998319d41ba4cbf8e1e219c521ca4318ae291265ecb7100860b240da4cbb96f224343b74cb9808e06ba342cb7303120db2340c6810d0a0a6265bc1e903ca2e2265aca1b09c22bf2659c62b0e4532166348c6b190a02ba617caa3185e2a62658c445004932be6d58c9f195b2dc46ed8ddd166e36f44034cab96f627443b84ca982ee1732653cb670b9a2dea3a0cb350e812d3e597877b16162d3a42cc85902ee1ec2652cf4b1e9a1b2c79688d896270ccc5188b12991710ac5c44c3797222c02604cfbf0fe5300e49d888897db388c1448e249627011c5bc488996122c4a441c8891106388c7128e1b1c1e2fb47064bb1939624ec4e146e18a9a2c243704bad802200541c3832108820f8a589cb7f0e4a30dc39448cf80662e2c5898a46919b0e1c2228c088b7b16f4467467f8cfe233a22dc67f119910ee21d845a8dc71b8c6ef443388663782467cbad119d2e3e5d68fa2900b14747a38f5e88bf193c56c834108c2201222ec45d15b2117c76c483388ba3b52333c45d1da5147628e8bb085a33d8c33342cd859a2dc4168883316dd2dae0b28c8a9603055c601487b82ae21ea4b1c3b512c52a1e5b58b7e91232244580419983322e3a4aec78116fe1e0c3ba8a86929725745bb48fd929623f2651c77f0c5a248241bc83716ed2bce5bf8b0914262bca4cfc939133d248e1aa89228d631ac45bc403580a200d2650c9170c16247436d4a3b94762dda4b7c93912dd0f3e03f83ce86232a0c1884c9f909e202a643c779190d327645888af0531326e59687289933219c5578748992f2c3c393413382662e2264ac7810e49324e2ed876a99232c245bf4c8f90ce2de2646cf610ccd322e4c7870d148d3226384875490f7050c498887b1805173e2e78332990f18b4351431d888e109205cc0b9063a2dba5d2c10f174a04425d3c5bd119900d605981870069044e0878ba702253216033806b04b10f565b7807d07a9320e5088acd12e132067a58c7f97623d7428e4c7d96ee007400b87210f460bbc61a85ad01162dd263cc81f181529f600e801716ea16ac0458a7c98ef29f45ba4c6b80e6027c12c4c6980e2026c12c4c1196de124c60885c498931e2c3c482989027007400d80170b56204a623cd4d0246352a60ec8a713f226da0a5cb670295303e58b87468bbb2ddc2ee8c0b8e4230d43d14c038bf22ff642e87b097e71a845bc4bc99dde2ff477848e591ca193a5b3c93f16f52d9607a8b7a96472ddc45788b1113e0a643c487a2913f22bc19a4591913e1642583cb7f0a7a2ffc3de484d909e36fc6e3884d16e52bfe346868b0ad12bb65bb8835102a1e9256fc73b14562a6255cc9f913e7273c4e149dd96e206d45d181b28dcf047c3738b6e81d703ac5b7496396f624fc38d4949824a0a724a2cb751c1a1b5470b8e2c91d72dbc6918bc890f300ec0f381b690eb2c3c5c348219616) (ReplayFast.packedGroup 6 0x2b34508802f091a13fc59d8b99064e18f46a18e031c2e2ddc0968edb005202e425a86a50f46206440f8df91b56170c4148bbd18da38bc3348e43087620cc7688ee70c763b8c4478d7b17f223046c08f27118a3b4431d8d7b1db63b8c5fc8d811e4e284401787d516ea2cec5cc8c6d1f523fdc2d28f991e2e3c8479d8f4f08b623446afcedb0b4a28447cc8b93114e3cb45528f35155e3d2c5bc8ec705a22e3442183c3108a3ecc46c8fc3100a2d7c7ce8d64972724bc6af484996ee131c26080b9005204b43ea8b75107617923f4c03314d50c9e0b58171147904b65bb873d0e7605dc5668a11098e1304017848d099202e40148b7f152e2ddc3ea8b7516762bb45898335196604b410687110f3221fc1938a6114da29bc3d48d62825b2b3450884c7098200bc24684c9017200a454b8b770faa2dd459d8b13066a18ac57680b7151212d4265853d0a9a21245368a6f1ac61fa441e8b930b2a04b26b1c0b91ac620944e78d258b36270a424c61114d229ac0a9816910fe1d944244cab9f863ebc6048b5e98db3d047a18b3318da168a5ccc16502de28f25beca1116260cd4284c62b0a112d560b2816f0e1a2df2590c8651a4900a60148b769627217443b87b0805300a45b949958c662d52464c5670aba16a2014c0290f1a2dd43cb8795045a286c10184c1096a13242658acd0b72320c1468143054a35cc5578b7901920ba44bf8995140e25841378387119126565ba82e9144605a40b083870e221e6443f831714c2159c30347eb96ea19c636f88eb0ace16a22f5cb75132a17dc5bc8b13035e0df40e281c10856109c66c826e851b1e543cb85b909c221dc61b422d89f62dca014c2030982131c014854d160d04b65cc828d16f100a65b98b77098e1304014893f1aee04b410184c1098e24fc508853b03762b3431987d516ea2cec3c48a3d0b7208b42f98176825b38e426384c109fe132c2648029127e35dc25a892f1e5a273c0dd893f0faa2dd43c485b9040614ec59d8e0d12ba37e478b8b3714223ea47fb8acd025a06ec3c485b9017232ac116817f016e1712096ca3d02de05c43ed863d0b462c840b8816f040602e456685eb016e19c460885c50fd62a94557812d16f12c8669b80b71a42112a424c7990e21112e1ad8bbb1db616945088f991b7e1b8c6bf8e051106386c1b78e311c8e10f422e884d1a8635f4701880d105238b44208e430cd210ec76888330c763ba47718d7b111e2fe44608f251b02230c79c8f2111e63cd422d8f4b11a20b441e18fb31f86149c2758b210a2621243f98fbf1f5e3e7440288d912de320c19a8dab154a112c5578ec6825b1784096422d8f1206ec10180b90b9e0b5c1168169140e1c426bbc2030a7615645bf4d659f5e3022144ce2305123892014cb73098e1304014863303722dfc05c84b50992132c5668b4d076a2ddc68cca11040614ec3ea8b750f122cec2dc8a3d198e050c6454cc79aee3122655c5b9035206042e788771209322e2f985cf866a173c14c4a3d931e29ac29988710e2e0a823f2c14d0ec9051e1da802e805300a44ef80cd90ce16c2014cb77139e2dcc26384c104061dc42d88241019a13246ad8b7f096a132c5668b4d142200a40a6871107821e6429d887f147a1fac2ae8b750f161e2459d85b90fc900a625a84c10992132c2638b4d142203346ad8b7916fe080c05c8acd1916073401486ab059a207c3f581b30382051c3b28b750e220f043c587890f3214ec2dc887f16761f9251ecb7901722e6435581cd00511f965528a3d14d500a65bc85e1034a04b4150898f0eb600a2201c7170a6504b65bc837d035e10ac0f28b7f06fa100c29e853b0a9204e409641478982131c0a387e48de31bc46554cc3914e2ae25ccc5430bc20a346b284928b8f30442e285e30359011e02385c686e70dcc4224ad98cf217543554a31920a305c48449958bee28c2095cb79132a2e243a9812b08490c9e43f8a6718560c9a099c8490a2504b61be8381025a04ca464ccf50b551a9616687a28b0b1614464451d99862e6468c851c88bf330c68c8b9908bd193e6618d191732331c3278ad9068211843528f5896db2e6468c8b6c908b330c42247f99a322e643fc48c19986230228fccc30a3d0eb668c83ac88b3330c68c8b99198e11621b9cd1917320dca41ccd19173220e232dcd191732196a335ccc317323464663866a889734646618b990895202668c8808977b34645cc8bbc887334645cc843886b734641ad4d859732159230fcb991a32187a5ddcb99177503ce5cc80f31b0737d470544eb8b0a13aa289c5850a2536066618f0e9aff2e646f94d7d973237c26bdccc31e2135de43b8b009aeb2b3450d8aaf154a0cd444842c3858607940d94d738f2a1e5c2dc8d71866a2a9268ecd7116f234743a94d7193be178c3554d6f8b722c026afc8a71abd35b649e867b12720cd43d149ff93fe17dc47f4d6b90fa29aa68ec9e51a392b463e38ad09ad3273c33d89b89acf022c0854d6593ca0df26b1c0b90f49358601c80649abf273c33d8b689abb19ec4074d5b96f210b453f44059732330c68c8405108a2ecc2254b5f8b0a149c5af41ef8abe38320f0c1e103de29120a4c153148e31640a44d599c5e37e44144d5395621cd454d4c67955e2de46668ab118ce2dc26a7cb7f1a9324ec4934d4793f2351645389ba9a87)))) (q (q (ReplayFast.packedGroup 6 0x1e543cb802919ab2dbc5b884c91ab6226c6ba4a5799c632744dc868d0ff6089455282c916fe319c5848a871602217452b814899732ddc64acb7f144e32545bf8ca7959a1e5c3ca8c9d0c993256584872481b72dfc5878c9481b3036c06c837c978316e4589464f8c9e19ac79686cb11c92df65118606946f090415049f3876a10b450749e590e2245c48049d9876a11aa478c78b01a920fe5bb87350f4500a65bb80290fd72dc43d4cacd114e1932352c3b5194d193650889708bd7046c08641bb84061e8a014c0290bd606ec30dc93b139e0ec22f5c1bb005217ac4978f2d127224f45bf893f0c363d5c7cc84c1096a131c5668b77005e284419a8b3b0ab216944538971154a03d45568aa7155e2de476385dd05b63b6c69f8b9913ee27ac69b865716e619346fc877510321e8a326cbbb1b562f0c2198d7f1c0a220c3ea8e0d1c3638c4445888d06b632bc6be8e011c2e38b4724843d0cce3b9c4478b7f005e15647d485c3171a31b477e863b1b562f0c2198d7f1c0a386c718835b195e35f47008e171c5a392421e86671dce2cdc2e18b8d1dfa35ec02388291b0a2d0231dcd7b11a223044618ba68c372dd45bf84c1098e08041df85eb8052173e38d8b768b8b30ac19340479fee20fc21d8ecf1dc63be46c08f271e723d3c64683c31f663f0c5af87f31f7e3ebc7ce8c7f1e9623c2014c047127600a20d2c1a5092500a602380290b5b2ddc09acb09143631c2014cb770cf604d46a780471276011c09a8b0914361ca45b98b75008e159c2008acd14361e5c3ca85b912e2080c014844b896a132426584f309fa0a342f58097088a1b7c17481d10211100639e828c826b19ec1da804712762dd426384c1172613dc2a4854b0aba080409a88a716e62b340238a1b16ea00a425a84c9098e13cc27e8b130256011c5ba802919aa0b6666186150132111417482d882572124095827306ef025c63b42d9996204e630085ac826b0ed40238aef114e1e5c6ba8b7916ea00a426084c9098e1bc421584270aba13dc2a48b73040604be5ba84f309fa0b6466c809704d5049e6b0805116f22abc44a8126808f2ddc33d804716ed04b64e786aa808f2dfc1da804681ab19346594047808e2dfc71c82011c1a2dd4106820f098e1304017812d05b63fdc25a84c909962b345b98b4d166e3ea45088b3b17320c9c31e8b931e5a229c4b78c8301aa24f46b68335059a20642f288490b8637e441d8b791ab631b469b897f1ac2348414b87991e2e0c5c144844a81ab12d426084c90996131c5b98b4d00522dfc023820116ea2b340178b3b14220c9c5cc812d05b62e4c4538c8312de273c2a88f2d0c7a3ea459b8e391c1a04e47fb86f11986270c2008d3713ee27ac06a8a110c5632cc3218099147a2e9456280e3025e1bb421585c5196e32e206ac3350f461a944248aa5103220942e18d5b154e37e432b8c6d1a423c5c225404796fe131c260853b005204b416d853d026a173c2a58b930ab213245ba8acd167628445cc88a7190636ac4b785a51f523cb478b8e0d02723b6c7fb8f99096a132c5b98dbf09e62cdc371861b1afe011c49e8cd507a61a944248d7d0f46170c5bc8ec71ab604ac7038819171a31b469082c31106386c6fc844904722c3470088071c46222c70b8d85111a38b441488bf1c9220fc28f843d0876230c3338ecf0c763b8c6bd8ef91e4a360479c8f211e9e116c4688d5f0cd2210471c404796e62cdc5668b7f098e130429d8029025a0b6c2e78b930ab22dd459d8a1117320c9c31e8fa91e5a3c5c7068ff7096a13243d484f316fe131c260853b005204b429e81350b9e152c2ac8b751676284409c854d096a13242658acd152e1cf439d873516fa2c4c14c862b1966190c22289e1013228f42128ba516f204ac37680d506ee011a3d4c6f113ca179441d883d106a34dc45389c319061a944248aa50f4627ac2e18d5b155a2a9c40c8c6d1c72348401986571bf2112c53487a919651bc621288a708a227ca1bbc377035d173e26084c70a7615745bf42db898212d426484c706c22dca096c12d16e508b642e88fa825b04b40ddc67b16ed04b671c84c70982080c78b802916fe2ddc25a84c909962d3450884ff1f522cdc27e84f31fee2b34096893f037614f429d854b0a922e4c79687d512ba2dd47068df90f1230d459d85b9064e2e6431e822d0b7227e449c81770bee28dc2e782a0845b34dc49c8c8319aa21242ee8d5b0256170c69082c318da08e4711844a825b131c260820300522dfc5bb84b50992132c5a68a11159a08b45bf84c1098e04b2116cb750f121e2c61a85b9162633541da8b070a9a11144e784251a322a9439089c30c662ab4553881513ee1bc2096c3b50fa9049e044875f16f2178c4ef88670e9100a60148127025a0bac1da8926825b049c1da8b7e808f1d4c1c0804716f1049e5bb8029025a2c245088d6316e613f42798029025a123411684c1096a132c2638acd016e2f046a78b2f16ea159c04b8601199621fc1748ae7040213dc3f58c770b5a0b6c0b481d1047208cc16e81270a16016c4c789d90215358e49d8afc99cb2ccc14e884d9e820fe47a14849955e225455247e5841a1f92246c93319c904b65b988491c722cdc6df86e30c3635fc69b835b109a35f4703888306de131c26087d516ea383470d8b0d1c8e10f422e80b71a42) (q (ReplayFast.packedGroup 6 0x2abc4338a44881710842054e818aba2df273fcd851019210641c855f108139f64328596973b2e6c6fb475783662e743ab43d387a635f2657ccaf1af9360677d8d8097372abc39d873d11362e6a73dc66d107639ba689c87f1a2535be39e8d6f066939e63458c9c9ce339c4716494992920fb2094cd4d0252352a73bc89d143621ba722c1451c8939d64e289eb138139ce04b8d8700b20f8c5fa887f05e212544824e718daa383a736cb1d1cd706d46814e69926e06aa518c871146139865088bc11b21394604b82e9031d391e0b9816b02e22e526c8c8a71bed1a5643b8334858f20ec34a41e583ca0b1a5fccb8f1f650f3602c83cc8eef1ddc6c8417982f21aaa0d2c1a50d552f266d58b7116e636fc59b8e5089df36045e48bf889073b8c72c4127890613bc0934c579ab2315a5abc5310a320952277cacd14360ff644a886e824f2ddc24184ef159a0ff45ab848316e22b340938d2d12ed2d5e0a38e46824f2dfc277848316ee0ff45b88acd155e2d5c72383b516e62f443f28895154637dc50e873d1cc60af420f8969052e00d40938b6e9c8f2abc580889d0d161a345cdc5f915452d5e05c8b01076a10744b48b7317a21f943884b01939622744dc43fd959a28b45ab43f59e823d0c1fa83fd1711051e5bf8559028d25de44e8df68bfb391c21e41f596e207d44bb8ce48907120c27789271112080c5458b72890739845bc8b71159a229c6fb8d2d1cd239c473484451cd22ddc5668b7109de229c6fb873d1a5a2dcc5e8855916f22e6c16b8b0110fe396c7358d61090617f414b4b9b9cda1cec6968bd1066a2e8415e8e6b173539c65b78041085a399449485af170939be3ba88190f491b6e1ff86da9cdb2dd41008a8a9cd72f441a98b85090617f2734cb77159a2dc473088a71bee2dcc5bc8d2d0e7a35a45b78041035e39a422889b70d1617e45e04e69838e07145bc8d6916de01041648bcd159a37dc0c78099012e2dd44b78d690e7a1cec19a8225189218bc4dc83850d2d399e2b9842b0595120e2ac84831cb6255a5cdc2bd0ab21e2c6598d610132255c2fe8b9a9ccb2de40208d189cc70cd42fc8aa09cc3333456688a71cbf2a8c50843258ab20a5c2318324929333bc03089489cbb376c6be4d13870e344a444cb7f1436222272dc3bd1c8534461de8d108d0718b43414e599df236021cec2e9073913be39684ee8c87190c3ec4e579396331e11283b089df2ddc27781c19422229c5668aa3199a2dc45bc804105922a6456f8b731a5a1cf40d681af1252071c0e281c116262f0415e8b79044a316c5c2871b13722cfc07a838508a21a5c0c78229046e02641378cc70c5d316e68c8c5b06f9395602e829c9ca70e7c66c4e51900e3612727c20d041e0a5a726c45108262702725c04300821d22722c67519511a0e3bc868283eb3d047a18ce507fa0fd40fa4e4381260f8a5e5c78b0a111cb644a8dae83fb2dd40fe825982c21b7a11cc71714e61c343e3872c8447088c11c854084af095c5e582589c83312404c8cb29c7b3614701432d8c020f8c43f832c9c6f31dc71ac6010b552f0639d8bc106691b966c288288d5f3d047a18b330db5144e35786e50a2521164218ca11089266e7688ee28db7266c36d4e339df2360479040cd96120332714c03115f9173e4338d0e89df2dbc27785ce9c4f0a2417985f09ab3380c6ac4e218876380c7218d599c1a251470b8d588c0b0fb41f4831b0c09387e721843a80f301e43b145bb812a16ec30080790539386619083e29c17025c37a438387062de25d1ca1110dd2cd62a885490a810c0e5088c2b166a3822165c2cb0605102e205837c87071d4c5d183829c132ab45cb8033164a29a26fac0c901260422277cacd114e37d46eb8b7916de2b342778dfd914e2dc45668d2d1bef2a7462c8a989beb2dfc5138a9916ee1e9e39e828d96fe0a346a744ef96e22ddc1da8445114e25bc5088a9915462a0439e833509de2ab45b9897f0f4e2dd417482010aba025c09c47a79422229c4e7867b1386331c5768cb3013227dc4f580330b362c445928a6914d61e9c43f82fd13320faa6ebc8a71b5d37262ed86dc9b5f2844566886e9b33219c58481ca9b2f08946674d8f870a35da6c4cf231e6a3c5c6524cb980522dbc26084b50992132c2638cb916ee2dcc27e8d891b2628a65b88a291396229c5668a1110ce2abc424873b044a35cc4dc845113f20ed44f98a0f006a1d2421484310086363c0d78b75038a071c6c34d958d1227e46b94d8996e62ddc27e8cb900522dbc26084b50992132c2638b791b122dd405984371b27229c5bb8c82886f2dc453f8041086a10dc6c742c7858e1d726c8c7191911363e5b881af125204d465b84630aa200ba6c6c08d174936260148b6f096a13243488b73114e2ddc65c8acd0aba36246c5c4c9159a356c3268b709b132cfc04b82e90c9a2dc453f8ce3059233fc491c9c10b86043a059c0510166248a514ca291121281e58e89b28bfb083450345ef8bfa17ba5a9cb0f16a5361e04b818e821f11444f8810f08f634c408183e49aef27c445389c0859f0b3c21b83029ae7272c44e89c29adb0a64325c64b194535964338aaf163a291236bc6d71d89357e42188449463245c5184d1996f210b41be4cb995e600a45b78cb916e22dfc5138b770992132c56687970f2a295c5bf8cb916ee) (ReplayFast.packedGroup 6 0x2dc45b78b7900822fc453b443b8892213c6e38e5d1c06187c68b843a83cb07945b84f1389ce13a42578b789cd72dfc49d872480772dc40f3803b1cd517b64c582a083f3291452681f90bd9324e4898c929b1b045c6c647578eae2dc23e8c7d10f9d1f660e187d89b0b3b147894a0396f624f450149a190ee26820f8cb7f09561c920f6cdd11ba62dcc0f881ec8d8b026436281089a832dd40ad86de99172dfc3c68bf696932cbc7518b750adb025c300404f83ce013c2b64b03904a2c0c5a44c579a462dbc69b8b511915196e4e68c0e887711244278dc71cba201c6c28c571bf2196c21d81ef1a813e0e5bf8b091f05265e270899696d3224c5b44cf98b2233e27c1c9070e493e064978ebc9eff08045ba4f7d85de3d8a7bdcb6f1dea063a7bcc4e10e491c4e5b782c90e253dde49d8ee09eeb147c4614f7396ea3dc61008c76884b11041da8424859f15c416745538e0e285c522427996ea08042a982789deb114422380f484f309e41354ed7885a0f0477a46fb85da01121acc3591e01175e50a8ed684872de44338b09191e090c2eb89070df52b0e5618b78997f2c7465f4f6f96fe1e0424f4cbf957e32fa7b6cb7f0f022c3c3934c858b56321414e45859f5216127b5c9df0bbe13c25d0c81f17413da64518ab897432e843d141ed83da0a727b3cab114362912212ca85085a1092250c2e90941321e3458c868727228c1c94f6593ea1a2439b80f50efa32726b6cb6f0c6e12c2234c4691ad92bee57d8b789ec705a41b64f618b6e13727afc15b04e1148e5ba8c770a4604642d54f5b9eb62d6c72e4f5580ae0ba47aa4c359ebe2de23dcc8f911de3cfa3dbc7b70f7230d45ba4f5f871e224c48a876e990b01f46424c4f8aae2e221accb79189e24f40bb859106b13d76100855d094d3a0640b8d090f45138e7408b7486c3139c1b042cf89c60b3a7adcc9f168235f2089c11702253d6605982969eab11346c34f538f02205c39b4d71912a308e5578a111ae128be51788908e4f1c9c62f8724922f02dc1748097088a2fd239bc7a318461cda44bc8190cf61e8a2f8cedb117e225c7778ef119d23b9c48b86670be23d267168ea49cbf333472f4f4784a208ac2534f4586b6112469b8e671a453cfe5358c2b14cd3b0e3338ec29e7b17bc1e64f37866a1ddc14c4f3382ca1c346b54f31942217122cfc939127a0cd42cf4ecd96de19dc7664f2f927224f4795c3351b213ca6020842d01d12b665b789df15b120760f5881c9e4f1ddc64e8df69e4b3bf47544f1f9e2e236241ccc8b10723c6a78ec6a11d8d3c6e36a8d1e9e33078c4ee4179989e05e40bb4c8f991e1d2278acb71059231ea56ccad902ed3c4e76d86a11abd3c461a889f29e1f057c2d144eb96f2277c2ea84f080f301e414b43df89d60f7a786c8191ab93c2e04681109e13125c6384f03876a3c0a783cb2f1b3228f2782c87f10fa332a781c44518893c060e582430a711556344855485a33d2c1684efb88a2311277ccd8905a13bde5a1863c9deb02dc18e4ef390663b9a776c03b035d3bae7a682d08123086c0484ee588ea16dc231852a93f727ec3a04ee196123afa622c55d18893b7e3848a449dbb15345848b06997332e4745425996ea157410c825899bb338466e4ed98d1a1a2c11289a31daf217461f4d5b96f20d446ad4e4781720f526b5c77515a21e72430cb2d1ad5214642888608b8b17147234ed585d2025c22281389a2315746884ed38c5616c24a2c9451c3d3b365b789df0baa261a602cc050a793b2e50e822c9d930d6c4034ec39dce3b0677e8d7e8f130ed47604713808210b40734703943e1e2438187130ea93b062ac853a9d7f284c6384ebd93e2339a75dcb3910fa298a62bcdf91c02203462b4eb996e20b241288c7a9d6f2c4458b859a9d6b3cec7a74eb3888a3aba758c22516d13abe04b8ba49d5b1c4437a4e538d162da2645cdf9177b196c68f81ef177923c666c83a51ca519ce33988f0986f19dc09d8c8a9133050c0ac8c3690b322640ac88589c8b04ec722445d911611721b7c36f08b93aae445888c90af0dbc44644eb89d6215a428c4eb10a13aa66bd88c09d4f35ec7934d7f9af63c92371c6e31afd10ce2198d7e9d4b392421e4d7d9bba35f2751cb3b0ace2dd2087c9f9021d171e2e38b6e99bb251c66e43e781460f9a066c0cd16f50b1e1638b76966b2cd45bf4ea19cde2dda74fc93b19853a7650a8b129b3336645bd422d926208b256ccad916dd23ae4758b7485870b0c5b84e9b89ce2de4274886709e12dae0b78b6a9ccf39ec5bb4683927a1a0a3bbca170eed13b62768e6696b302c45ac419983322dca6acc789142e1c642944d179a2e35626c4cd8916f52106420866893ff27fc6b64b6993962da2745ce8b1bad3a6644e8ba29d173a2c5084e95923a0a82745ce8b16ee3986566868b1cc13a261a98e889d172de45b98e8b16e2049c5bb8ccf00822b3474a8e9791662a8c6668e8d170a0af47304e959d162dc40938e93999e2b34748ce65199a3a3e4538aa29d1b2dc40c189289d172ddc093808597262dba03cc08500f1061e0c38183052d2ef65de866890f721ec19a4e89830e358268ecd1d16dd3a1e41288150065359e0918d669d0b229c54c4d1d9a3a0e02738ce2d1a81345e7388d169ca7394c2d547f989c2123221dc7f90875261e4c38b6e9d07))) (q (q (ReplayFast.packedGroup 6 0x36454187d316123afc6a08c6f184903662c38b7700262dc417585210a6203641c2810f076103665bb801316e21484298810f01da161c5bb8b7b180e004c5b8805f16de2eac297834f0f32041403982eb0a4214c45c0868f0262161c5bb8c0700be2dbc297834f0f320bac29085310ae215ec06c8cd109be3b845ba88f1079631da098cee10b4e17a414e407b80f60a5a087c2d70d1a13841ff40ed8b0e2ddc5bd8c0700262dc402f8b6f05d614bc28c85210a6204dc5c0849b021e0d3c0a780ed176e0f2416b8b7707620e145c08a83022a037c098824b16122ddc75f424b94fa169c14e824b184a0b745058c6f131e189c3e943c98f3204141e48ee114f90f260308ee10b4d03b65bb83b1070a2e0402f8b090792045475f8b6f14fa03b21e4c34f16ee017c5b783b1070a2e043cc810509662ddc02f8b6f022e01b453e857907922e92259cee101d9043e2c38b7716f6017c5b780b30a4214c414b80a1013e01b463b810e80c30d3c2c382eb00262dc45bb8b7b07620e143478b8100be2dbc14e803d009a0dac5e380610965092e5bb87a30496208c14e40ed8b4e11ec076414f85ae2ddc3c08817029e2c3c51d8593053218b43e0870f013211c43ce87a118ed126e058852a826f161c5bb8b7b00be2dbc059852f0a4214c434680b90a56126c3c684e114fa0b5c09b449b96f62c242c385310a5e0bac5bd801316e22ddc05c852b00be2dbc059852109362ddc345868d013e01b463b8f088937028414b83ff85ae08941ff848d99b61b7a1ffc2d7044a1c645128528879f3d3463f42838f0230f212bc2751ebd044e1748112849731f41668c6a84933ddc625401396ee161c00981ab80be2dea03bc6911a3900c65b9829d126e02a40ed401396de004c03b85190a62028403e8c3880272dbc00981ab00622de45b780b316e500c644e80770a3214c45bb858705d630b45b782c916f616d458489cb0c12219c03f8d071382072c346868b04ae2d5c1258907079e054c523863f04920a0c43583ff133a027c1fc803087ff272c26643a59dda0a721b8c16705d209c203bcb730b0e2ddc2988521002601dc5bd893b06e20ec44e58b7915060bd45b780b315060bd45b78b7b1eee2dd436f816103550dc62c3807715060bd45b78b7b161e24ec1b88b77002614bc29085310d1a02e4344868b074a3c241628b73004611446738b791eb10ea602c88fe874b1a343458497053212ac3f1437196ee0be63c080ee8117022c32c403b89d200ea17acb7b127621d2134c335112d096e08b8f0a80ef161c5bb8b7b12761c6c5b7807716e6338c1d88689006a02e400988a71c9a363405081ab96b20a5a03bc58716f624ec5bb88b30e362dbc009852f0a4206ac03b80b909aa2edc30480f5072a02845bc845100ce1f7203bc1ab0b0e2dec49d8b7711662cfc261871b16de2c3c5b981890f0214bc290853100ee07de5bd810f96ee3dda03bcb750dbe3504174809702c219540fb8b79008211f45e382bd00ee043c14e80f50206049434685810d5907de4e58ebd1c9a008a0d5c58716f624ec5bb88b3167e1c6c5b78b0f16e614bc2908531070a33fc46584ad0762008c346868b1e1104de050829681df2c2c4a38c1e81c32ddc40888350f4901be41e849a8027004c5bd405d96e6062427f804e806319ec05c8b6f05922f5c5cf829c802714bc28c85210a62161c2b8857b1276004c54180df01c206ac1878b09006201742d8807f16ee01bc020805f16dd01be49d8b7700be2dbc164806f0762391c077829c80bf24ec38d405d9612139c541893b16ee273c4e889cb11ea2dbc1b882c900ba341403e806f053a0f8402f83a5075203a405c813116e6062453b8879147608dc17782f9171207dc53a8c24826324ec3cb87950f1a2ebc25e8b7508a21b42037c15104b609d4110405d96de0b245eb82570fba017467d40318356004c541893b10ea2dbc0208b7716120c3c07080df05ae14bc29085310ae215ec1ff89cd138a23d41348b73031200c43c0868d044a1a2c483870915fa29643aa403196e62ddc3c08b09127612347bb8a1314da2dd457e803105ea20444c186ad1a82025c0988d3118ee027c09b829d17120134037865484d324ec43a8b6f00822c2427382d704d10ffe5bb858712760b5c663893b00262c24541853901be28943848a4716122ddc3c0893b144a2bf44bc852f0a4214c435683ff1eee31bc6a08b7284d32ddc3c08a1b029213645238c73104206b43848a89059a08943d141ab802614bc06f81ab0a422ddc5bc89cb1276224c72683e3012e08867bb8b748357161c7c08b7880472dd404b82e91a822fd2009c52f0a4214c45bb8587180e088400a801316f211f4273893b05ae33d438d8f7716de2dd41648ce314fe01041d88cff0d12089472380970356008c2918b7283572dd42d5829d13fa09a40a880a70a5a06aa12fc2c90b5632140a8859c84432c242c3893b05ae14bc290853116ee272c12f88671f021c6c4498e5707622dbc7268a2501720b241108afd173e3ddc5a48b750b56025c63b8b729eb32d647ac4f8591262ec27adcb7910ce14465bc8aaf0a21317662e8a9a80cf01cc03383e880d3027403483e89c3b213c5b98dbf1b8e3d6a586ce010f1e38745864bdb913a2f6a68bcb6f0c6e273c2494a0993e2229c43e88fe8d0f0a643438a088c3f) (ReplayFast.packedGroup 6 0x7cc0c484a105d20f2c1d741f396ea2e0c3c685870bca0d847be84651d7501be56a826104fa07cc5bb894717061e340378c710b0e1794177883509122e2c13f886083e72dd425082e9075e218437b81f30e3a09141d1858f0e3d24ae5b888a91905163e2c7892a87932de447f890b06660e641e44a6d828604ec51dca27159a2d72244cb7309f62d34244836c945f1a345bb4a0193f62dda4fec2ef03ed27ee0a1813b0a55279e4528eca93432dfc6028540933b3a8c2ac8ceb0a65265e2ae809705d218040858069053920964ef8b17157620943a344e39efe138a1b3cad306cd260e4fc8f84828f2dfc2328587028d0d9e500836684e72de4139876e92f321fc43e8bb492cb17845bc49558aa2313a06dcb7f1722036a4a0c189169924d62af87db16e91b8e3718dd108662f0c47ecdab1b522f7c6e943c596f217841e243c796de010c1e341f9955607e21acc35916f514c62988b7891eb3b545ba48999c6e2dd244bcc591c11171e44f85c68d0f16443434879868e3b5a212c347084921d64978ed88ba324d4729443995f61742030c43900c121ae5d08b7690b705cc7994859927631923e8c143186d0a4e14987d0894312845b9404f809e2dca411ca151341022e50a808a9043279c58147d399262de23d0cf5316ed1e264978b688e8b3d745bf47379e522dba393c89716ed0d861a483608d8b139c72f468f8cf6391a342c78916fd19ce5bf874318aa1c920fbc1f716ed192e17786c48c7f302c5bb435f86be2b5a318c73716ed189e4a08a2e8b0324d43394523926a192a258c14310b103e664d8b7e81032ddc2c08b7906a6107c20b834d0a46259c51684b1116633c445980f9083e148c2c08b7906a6105c1a68967145a12c46a98b7b16fe15741a3840f080e1084666808109623334459841f0a461604296cb7906a6105c1a68967145a354c5b88b7b16e6101c5c9852c810302042f4ca2d057a344443f85c701d73a145664081970a255c0108acd12de3a142cf8335012e2dcc0b08b7107d21804196832f0626020c1888e8b00cf019c0ed8937013a027c75780eb179631da033cb7100ce02042e5c0411251171e39e83350e7605dc5fe45af85de20ec32c45238a4616bc2ddce9f16f516be25885810b4f2de44598b7304922dc46798ccd069a0d4c203852d96de01045b78b711d1a16bc14b452396ee1084207858116f20d1c07c84b10957105c4598a1b0a5a3a8c2ae8acd19e62b7c742873d0956148c5438a410fc514b65b982e9012e042402c8eaf0a5a2b3450480690c02095c14e4581896215e64598dae8a632abc5088b7b139605dc43385cf14e63c02039c6890c6201cc4d9452f944e34d45d18b090e7a173c5288a53113232d228ccac714f1134624982cd0b8d03e62078421116603e41a98b7916ee13445bd40f9883e105c0ff80f90faa07fc1a68b7909622b3473b44d196e6382c34489f9176208045bf44b782ee3652258cb77076f0d445bc836506c6103c20f841708420edc1b2836303fe14621dbcb7f12ce157453d84d1096e16dc2a080950ec614bc03f83b7049a091c258805a8a5f02543b1807f16fe15742a0854d16e60edc1238b7b13c212c42e0892f0b7514b617484de8a432b3442445199166108420b840f16e60d445bc85190a422dea295cacd1ae1148e25589968a430584162893b1396155404b82e909be14844648e3504e11486433893b11fa3ac228cc35116f2105c210891f012a1d8c248c07f0b6902962488e28804303e401080a489bf025c65844d9943634e2266c95516e1130e10184bd8a9a2b8429e44b39426326a24dcea314262bf2246cb770e6a3a0221dcf7916fd009e0ee802718390ffe3938b7e861f0c3c67a43cb82d21a12186cf991f3a0c321e4c5e10ea10c367d485a5195509ce609874480db027c036827084972b345088c2e8493289c06c402783ba009c1b642438d1227e407a4221959a2bfc74241f78e4230c42f2414f98ba2a7209bcab1155e2dc40208b788263286c6a94119961239aa087c83b15a627ea076c7351609036656688a7185d028600a801108c615741f1409188a211144dd408b90b630fa03dc8391dee347a039cb6f13aa2aa2009c01316e500f65b7803d023203a2030c43b1c3d004e175801316e22ddc2c38b7b00c22de434788930d162dec5bc89cb16122afc6978d99048501862c385310a4214bc0098b7105d62dec0398b7700be2dbc05981f7011601ec03f8b7501220a5c0508b810b4e29f416b83b112ca337435680df062e0182050c1f70b0e2ddc03d807f16f6004c02f8b6f016614bc290853116ea0244045829705ae2ddc5b882250919022e5ba82e90a4214c40508161011501ee039858716ee0bac297807b05ae043c5bd8b090b0e16d40098b7100f60d3c16b807316ee301c175852f0a4214c42bd80ed17020ec41c280d90e4602647708b7514fa09e42d38c7704e6337435683e901be10fc2e5830c81b3161c175801316e22ddc5bd85310a4201ec07680730a5e036409f8ce1097a1144622822081b30b5c14c80d8821f1e5c3ca878d044a2ebc25e8efb16e903b616b822501b314b40b4824880f72dec584858716ee017c5b780b305d614842988b59052e028453e8ebe80e7161c5bb8b7b00be2dbc05980ed00e6028403d80ed00e601fc5bb8b7b00262dc417585210a62)) (q (ReplayFast.packedGroup 6 0x34dc1ad884f086612343ba856f14f11a1e71c8e6719c2123666e8cfa847b34441e9881919f212342b78d1d0efa1fd436486cd130226c4343823d1a0e03b267cc56f0efe206468e877d0d9a33e268ec7350e41344669b835b1c39341e2c38f10891b04ec0ab848c9a0b36fc5b98d3716a2350a67bcb7714f236fc3718b731a0e387466e8d051c721e841b78d370bfa2d4467b8d4318ba348a683c35b1a6e1e82682cdbf0dc63374138845d0bfa38e253ccdbf0dc60f4c66e8e3906de17f467b8a7904e133fe2228e509793220c5e44cfb86de33dc2fe4bc997920dba67bce070f1d215e42b8ce19b7e1b8a42bc0f319c2381444188571c71256e1ad884e84e3381c67b423b82c2256c11d827099ef380c23f4ceb9436185a670cdf916ee38e442b8cdd19c238741ad84491a6e348c73d4c3796ea383436a8c3699c3383c5ba80f30abe221266ec0f31c0e220a66dc6e31bf203cc702888280d30234034810a99a30b343184cc79b0a2de2329c2e9075117fe32985ff079932e62288ba49927155c65b4757997a3a6c3ab4859944e324c176c85916f5011617685570afa0112652c937035d32664718ca499272dcc65c8b75012e326405c86890d1619ec346849716de3dfc53d8cc70deb2dec49d8b59052e1bd42228c92998f2dd42ae868d00262bf616b83bb08e613842a3854d15fa0baa65ccb73159a289c5ba855d19322a3634588a7147621dc1008a8c99333264658c67b16dd0e7602b839c995f0ed448b4c99993232ae1128ca192de2dea64ccc7d01721a2429482c5165a2cbc5738ea31942008e0a9802316e531f639d822080472dd44308b7900460ed42318c9880472dd4100802318fa11446738b7a99432cbc5ba80970172328410dc21b077a01d2650cb2d0d122cbc5b980b90a522dc40c48013058a05640a28ae715d22b7462f8ea3193614ac3aa8b7914b2139c23e8a4709ba2a0c65c8b7a99372dd45b985370a6a16dc63e8c9999262dea294cae915ba317c294870714b22ac45254c939c1602cc2288d32991f26441f34c7d888a008a63cc93b077d1e8639a87a091232a0c4338d5a84631a244c1422d942a08b4118889098d7279c6cb41a3834623fa632cb3716e513be2778e58929f2b2478048239126253c4114079870e01e25d9c92f1aed210e72c8d811766210a62ecb770e6a313a62cc3510b0e137262ac05709f1313e5bb867b18f116fe16485be930f2dbc33d89868faf2dfc7b78c5f192d1b9e6a68d4b188e1b9c650427b8fae09ec5ba430d9f522344186411796f632e454185b081e3045c0784c3996f20104273842d06a2041a5e4cb0d0bf92e7e5b7867b025927ce04089f2968f24bc5bd44a78a82301c25347d3828604ec5b443a98fa60ea40c748b588a227e40c74897912e2a92236cb75011e309413541dd83ba2dca233cb9f16e1005600a801116fe11b423347db911e22d45d98ee68a13142469b835b0fb514262848d2308921f6e6578bc9189d14261e98c4f179211246908b731efe2dc428483d3189e2f242248d211efe0834101820f0fb628e45c28b438e5a2de2284c0351c9e2ddc10182d7058e0cd439d850916f52bfe14b84631c31028622680970642028242dc449100d1f6e5bb866d18721aa46a3456b903218dc58e885a81c7038c08642939222243c149856b0f9d1b765bc8b430fb61b72489cb7109da2bfa3e9c057088e063a36ec4951b922d1a2edc7d31226176c36e422b90fe3cfa113c22b044e1332629c17719cd313e1008e391c4127662c389d898972c2c61eca13174130ee1da8f04825b04b45b74c3996ee20ec3d24c379c3638c2616c1291c4d120e76d86a109053096035809f07d1142609d81770a11307e2db8360983b0cd456b4c13939e302e31b86b4980b2dec1c2893b13792f2e49e8bca97fb22a421d4bdf87220e3a5ebc98f1e7d2f1e5668f2f19852ede5668e8e9757227461145178a2e2dfa431ca11131e0a844318d0e97530ed41dc888916f52e86751855d0e8507760ad81e303b90f2e2fa83ca973f00fc0f3875c970705246398a4d199a13320d1c1a31211022e14c859101152e066668ab10b812da619a80ea96bb3334558897e96af333409b837c969326ec62989b88ed31c3c3b4498193aa260258bc89d155e053a3bbc73b0eed2c1658e8b2119ee1842581cf63191119ce3398b7e95ff32dc4ee4ad78b7209f256ac8a704f92b4e11b826e955301346954a878baa3262121c8a7048529f645883328adf2ddc39a856e8dbb30ec36e4a7b96ea05844754a799e8a2f2253ac8b306a22cfa517ca1b0402080c3f3c2eb0e4a1f9a186cfb30619280649d8af2930316444dd45cb8b962dc234cc1771cad145e2ac851683931eec0e4869892833dac5bc46478c8e26244c041dd96e607745d481de925708042ce4673943619ca430cb7103123c52045c6bd011519ce58586728e3f17e4424471d86ca00d22c7ccb703651226273847d12810f2e4898498875f2dfc49d8f8287472de42738041020d0a165bc89cb191d09fe6668a11154907ce3d4836116e101be4a389f1115228bc4e181f300dd09f65138acd153107ce39e8b7680df28bc5008b7911522ddc5368357027e04ec5d7838510fa27c45138acd154a13a41e480590be62dcc4958acd144e2a9414284e916f20d5c4f88947031201bc0c48b7709fe) (ReplayFast.packedGroup 6 0x388672c8c5497ff3b3c5ff4e1f8bee11a26e9ce3d0ad936be71e8e7e9b2b2b346fb46f7812e1bdc55489969adb11145ba82590e222c9a64fcb85020d301649d8b5297ff301464f483f9c7214321a1cb7f17223db2014c02916e219ec40c883e84d32dd404b855d1ee100a61a1889d16f600a436386c3198209a2014cb7b0fae0d0c014872c84772b3456f402996f619ec1a1823b00522a564338aaf04e6267c46e8d72933f2c7449e81770bf23b7a11dc17d0e4d00a65bd89cf0cf6024409083430c6e0bbc40c80590bc2139c5ff8e891bea341c2c383510b6e3b346b684dd00521e243938a950e76267c0bb8d730476048c04c8d8519492ffe33d8b011b5d0d0e45383430bf72dec33d86a51a9d0d0e5bc8b7b139e19ec5ff8343078b1aec36386fd114e0f121b7ceb906dd0f1621689cf0cf626ea1a1c8a710322dec31b805905de2ffc071c0e3173e05d433d89cf1c120f342fd8343078a320a5ffcb7b17fe1b1c3618cc1114e09a25ffcb7b114e353c6ca8b790cf62dec4e78e0905de01640488bff1ba61d2e1a9834d1bea108414b810d058a18bc0ba875b079a05dc2fd89c3068623dc1e2874b15392ffe5bd89cf0cf6024440c805917fe387c3d1842302fa192c39d8177198208ec4e185f910ba23b43d84e1f8cf6273c70486371032283c393883f173e05f427c4bff96f6273c33d8d9501222ffc70ec8190c6e0bbc02c8e451ad22d2449c8335029e33340258b75159a3c9a134c9cf0cf6270c134475b82ea1d6c27c462f939e19ec40c862f130d36565bd89cf0cf6365435d86c7181605d445389cf0cf6270c0bb8e198e761c9a704c18102fe302a6cac8a716f22dec4e786370cf620643eb8dd31a0e2e7c0d2883f1b29374e5bd8dc9939e19ec4dc8daf9c8a09a649c82689b2b05d427c412385de02340c786b30246345a2f0c0410bc22e7a025c6f7132e012c6064d6b80663cfa67bc0930911038e06e80e28243062c393410b811a048421f810a996711f426e4bff9a5a1c9a27ccf3d07890dee0c484f884770cd43fa8cb282e711445ff83bd05d208046c3805108c616dc11d40fb82e6059431687c11ad611c404c8f7281ef03dc23d80fb19ee0dec6c2c101022a360267bcd3102063602409c06d1025316e1018c138402353a5dac89b1845232e5b78b790082139c1d18e550ea118be08f8c128adb385c286c55f1a010fe63658f2d1e690f9642c83fe87432b34504439f88a227c42b642d3959a258c1da8b7b16de229c5bc8b6717fe04946c8811502021cd439e873b16e201044b78225066a03d41d88451070a0f9404c809716ea3124164862f0d2d04965bd8f2f1b22229c169896316de28441fe8aa3026e33345bd873516e22dcc39d873d114e0eec4b1896f044a0cd462d8d951b0a0dec09281031b02026404b8b7518923a34164862f09aa039a169cb7b1e5e364439a8b710e761cf44538a110e5a2edc4b78b79199a089419a82d3070a232c6c283b1138610b44f589f716de18ac4b283f9188a2dd46248723013218041f587cd1d4621fc0818a6b1d0e01da169cd9116f625bc19a873b044a28445db8ccd0e5a2de47978b730e6a2dc40c5873d114e0b4c43f831f02060dec1c180410bc22dbc38d89cf0102270c2868b7513d627dc7438f3e85a72dec4b7822514222edc39688a71b5e33345bc8b71114e04dc62d81e506f636541cf83a1024a0fac5da83ed01322dd44aa8c4905a618bc67b86969b5f2dbc4e7862b1386259422883f9188a0fac7208b749b331cec54d4d959166114420789b69b0b22cc1c28407137130de61b8df916192db67678b6c981720646054d8187ca2ffc1f54d7f85320cd466b4d7d90b61b9468f8edb1abe1b9c202467d9da219f26bbc93b1d3935c649f893b0a75326664c8b7a9a871ea41af8b70819b277c066497f96e20624273897e98b3139c62c460b8c162fca69ccf250c7230ea3fdc7fb15af1e5c3ca8ad6993f3b0464f863892872dec4a18ed290d705140ab879710d525965bd81770b65178e2f18964889311246be8dbf10b534be539898f090a18d46974d358abe3382699c4c501f127b672e8b5b06b5271e4f689c7138530361748c0c87ef00e40d783f1926e0fc41fb8cb69a5f2dec58e879a9a5713545d24d1d939e3dea688c85b0dc934160bb871a99f7161c07a439b80ae0e6a67cc86713961dba67bc6751965338670686e486b70d6c6be8cdd9b7e3b22632c9b11c7a31946d44bbb97762f22581ca1716050eb64ad83ac993f3bfc6bf4c559dfe3a9a61dceff1d5120ce77e8ea68fb720cc3ed4c0590663ba25edc6670fb52db63338ee896af38bc7524b199c5e387a371c6e31c0910ce2198e04940310cc70340f3886603ca4eccb6d101926c65b68e028893112464f484f8892213a1adc35b193d26062918f6480f31c4403c493182d61b6c73e47d18aba30ea2e8c8930ba1011622780448f4331545b944b389662dfa366c9d916fd1b265578b568d0f04645bf4631885a30122ebc67b17b50a3e58c828e8a432844290456f94022dfa26cc13f0fa1129e26c8b7e891b1e845bb436f894e2dfa138c9310bad08f611e8d2304e208f469184491c3a38e411e8d230892213c219848d0eea29e440b87350c6109c671c8449109e10cc70e8cdd06de17f46828270847b19ec71c8cf716fe215c763823d0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec6b18b1f16522dbc5b8872d16f201042338c3d159a02946798adf14da036c54086c5155a2e4442c8d77147618b40d781e307ca32bc4a58b8b13de126413182610b650f965368acd15be2e443c08b6f16e21cb45bc804116161b140d78c0508ce30f412183e5037e316c36f418f96e2063c0d744a7914e39d2208c73b1add0dce7688ee309dd0a0e78e8372814b0a0c2dd8249014a2dea17bc09915fd070e459873b0e7a2e4429740a5944e1e045878d63163e2ca46028b75174210445bc84a7050617dc60b8acd112a189c37480db15be33cc28c83350d020ed449d8ab3024e252c05284bb0132070c30c8c8f05ed10465b78b7105922b545bd873b0e7a0d0c25383030ae615f45b7828308ce2dc43c08859144e2c3c1da8ba11722062c020842d0bea1cb428a808116e21d740f48b6f03ca29dc30f808f07e610441f44515959a2c3c5138781199a1b145aa8b210bda16e2233cb75180a2dea093cb911945013e5b881e7009e119c0938ccd150639b2253c2eb179a0a0e1758a2700b2129c222802916de39445ba8b2f0505129e0148b6f00b22d3c5ba8e5108a2229c4db8859094d0f963c08b53161e2dd41f283e684f7389413d8e228913007c00e860a8033005c00c860a87cf394422888a7136d0f1e7608f1d17fd0e8e5bf87810ce50c0e02482d396f62dfc3c08d48851f33e45bc425b99be07b2113c68312de0a620e4c907129d012602487ea8303274c1474049809208040c04199848617d456688a70d8a25bc3968f2b152639920c7c107126d06065bd8b750eee012407dcb6f01f62b3445386c50f52010411340fb96f20f1c07d411188ca122207dcb79113a2abc142817510ce272c3b788e111ba03ec50f8a1d044a390207dcb79113a2abc142817510ce272c4b881c881ef206c556865a809301242fa8049031a05fc07b85ef16e103de5b787b500922dec07b83a3033103de5b787b516f22dec07d8b6f0f6a01245bd8777030206343908f77142205fc2f78b7900820b7402c85f3114e2b344b78bb71d0a05dc3628299044a062c64387c1035e02640f1825b16f210b422280b7031e03dc088425b81ea0ec41818451116a0e1400a825b01ee11bc695425b8ab20054342853b01ea0b4c228829d04b63a3426a4303955a2b344538a111cea03d418188ed13ee1fa207dca1101f50e8e0c48b790eee06347bb80b302fe17bc2f9896f05320af42db8eb9160d0bee0c48b7909ce0104344893b0c6229d41d1837d15062dac3e240498fd62dec5b787b50a2a06645b7851516f61ed40248b78833328445bc80fb914e25bc5ba805911d639444f9883480931ddc5088acd12de0894024892f190e2ce443e839313e23cac32384fb17ad01263ba877712de089407088a7159a1b14508804101f61dd43bb896f044a03844538acd0d8a3ddc0208559002a06643bb896f044a1ea456688a70eea2c7415e862d127a1f0432181870132263c0d781e703d608e4150886510e2012412089310b2e26344c989cd07ce2ea45b289f70b362e5c17d4199866a3cac27d819881f73cc44af8775163a24f43e08643147a0a8475187ad0e1a08e407d8dd31039257e19a8f2b154a07dc6838aad107a03d447689eb1ad50666453805901ea07dc22888f705de36440cc818f08ca33da28acb6f0f6a2de40208b7b0d12145445382430bee2b344b787a9085a0ed43628d09140e2dd42ae80811cca2a4c7958335031233444af861f14ee10542364a93950628443448041163a24f43e0898b0d86263c16a8b82940f1a0c79b451596f62c745b78523125e284443d80eb0486145444887091a5e291a43dc89f10f520d60b4845101ea05ec1128d090e121d522f7cab10bdd20460598c1e8f8b0a841728ca489f713ec23283cc8f6b2dec4b787a594061da65668baa8e9325bc5668777175604ec34c4721902220d43e287b48bdf205c39a87688a2b279c70f43cd831231621e3c5f7096d07265618749079a17bc1e340298cf600a2064cea3039100a601480c916ea39ba064cb7b0a2a00a440c8e4d0192391c39040c9805220646b68e4d0a2a2dec4ef8e090052206402c8e55019233fc2fb87a50efa12da064c81913be18dc5498b71019225764ed8a06819306241da8819164e38bc06485b712ba1e9272ac9df0c6e20641218d4516021b342288e5115b1393628a872c81b72dfc513823b14da036a390c8190e421e940be877d0efe16446544e478b0e35b66b687a49c8305dc6b94b27888a2c9a328c65116e938de4218f209c5f0d9438e80650bc6275435549ed9b8e27b26e9c18b03ed35b63c08b7e964f0ba4593465185d235b22ffce0f1ba62dd228ac5150cf600a475045158bfe05f45ba851516fe19ec7178b790052206402c86cd0e6a2b34453896316e21b140c58b7b0c6e273c5c9817713861554228808100970ba402545ff805219ec0fb45158f0200a440c85148387060435b81c30bfe1942717cb7b005236544738e2f1c6b1dd4714cf0d02fa38a2717cb7b1b2a27e447384510052303602c8b75181a18bc0ba8e298cf61b346544d9596f619ec4e78d448d9b1df439d8f0c80533654014878116fe1dd45ba87f70efe1df410186b385de01645bd86b30d9a11cc6b685f712de3422359c0590e36273c4518177137605d404b862f0d65365601487f58fea1dfc3be85b91b29) (q (ReplayFast.packedGroup 6 0x234c7788e59014a32341e1830d18fe36246af88391c1a025c0b981ea83772dc42738b7f0376172c23141f78eee07dc10cc96f044907de5bf80f7009e28443ba80e1114e33ec4f589f700661ee20f8c063009e06620f5ceb90e8906ee6d58d3702f22dfc71c89450a1215741b7419990ce272c5b88189097e22745088aaf1aca392c19c417986b638f466e40a1809e2dfc0318d0716f2111405b83b5113a05e45bf80a116f505e65ba8f550aba0ba404b8acd1e0a39cc1d48b7b0c6a272c4d58a9e81431ddc02780631a0e2de45088aaf113a272c4338b1d1a1e1dbc53780a10d1a14c2050c7770eea2de444e818101c202842f2873d0a61028641e84ba80d334dc1b980691cb1018e5b78063014101a6373884080c7013c5bd896f02f22dd42ae8b6f12c617bc5ba8acd16de19ec027802916f6018c4b189cf103218dc0d28d1700d215745bd82e90afa025c0488f030fa22aa436d88ff135616ca0c3cd5f04f60a045c6417996de206433d87750c7e15ac5b789cf103219ec31b81a5163a345c2f68a11066a2a240bc87d916420a82031c7a916de018c050cb7f0f021c9c2f68a270e7a01ce58581f080c7013c5b7806900c61e043938a8916162d541c4406396e2018c5b78b71009e062433d87751d420bbc3d081eb04720e22031c04f16ea01742ae818916de19ec40c86a500c601cc5b7867b1422013c40c8a8901422dea039c1f703760bbc267854d00e62de41a484e7030e3bd45bd4069915e22c4034418796f22dd40ee855d044e18145bd829d072218dc08a807681432dbc4e78d1713b61b4c4c78b0480d32a5c684872680c72dd42ae839d00ae113417480a100d2018a027c40b009d04863b6877304b5013e0278b7a814b3cb4297404f824202945bf83b90242090c5b88a11009e062c075404f809e1dfc092ca1101d625bc19a404f8b2e2dc4508819906be11040528b7f024a157417b8a1101d604940528b7f0aba061c0cc84410432089c0b082c50b2e2dc4090851916f2010450886890e7a05dc30c87c1013218042d7893705aa277402789248c330b1439e8177193a3a7419a42f785ee03ac19a85c705ae344a28cc0f7163a2844344889d1d322abc2e78b170a3236645658a5314de1cf42e381770efe271c4a58b8a85ef0af417b87c08b2f04845e38b6e844f023c6128c76830f089c090c199024a3d545b78819073a02e40528b7f0142025c174844d00ae2dc468b8d671552061c0cc81251eaa2dbc40c839d0172345c174844d00ae2dc40528b7f0eea3a8409087af0dee1f0459186a4830f258c031c09705d215743008997126e056c6a080630406061c60c452f91e614bc79c45859e5a231c79c8f1717fd14be419863918a914564538dc887730ed41dc440b9422185a17ec27504cd06663d48b7b03322f1c0cc82fd16e214bc0148515014a2dfc781855d076a3c143968b79159a229c36288ff081624120cccb7b16de2dc417e852f0a2a2c743968b79008210b45088acd114e020434489f91b223cbc3e98bb712de1b143648d09066a1d445418199131628c45b58e95093114be5b8872d16f201040528b7f0a2a157465781e30e5a2de45668b71114e3644362818b035d0bf617e83b984862dea17ec8a7014a2dfc28a855d04760bf44b183b916f50bf653c8e391b562f0c69b835b14022dc459b8dbf1d9238f423f85fd0e5a3b1c5ed8edb1a2a2dbc5a88d230b2e3b3c69c8b79114e2b346fb85a50476145404b82e91eae3e640528ff716fe3f2c5bd8f1712de3cbc17e8343044a0cd44db8e0f04b20af4420852f06e616122f9c097088a3ab22bec6bf0af917be1dc85ed8efa38622cbce391b7e01822becf050d8223fa205c445012e0ba45bd86371032020433d89cf1a2e2e7c2f089f71356246c55488bd0db61e7c3b88a8316362c541c0840b12321bbc5d243b98cf620644538243139e0ee407a809104061dd41cf82e9012e11b46a0829d009a2aa47288d168a5f114445a80510649145609284ef8e6a104650880ea844f1ddc50887d3044d04965a188a7159a2dc43628b7509de10445bd8637103217845bd87750ad604941c444ef96862dbc5b8804108222b345ba88a70d8a0496453823b16f62dc45668775014a2dfc5088d9112de1f4c0c58a071e5608941ba8445016e06bc04c8d8d126e36140924411914e320c5ba8b7b05fa2d0a1dcc7271ad21cf40bb42fd914e2b345b886c504761dd4508896f1b223cbc58e80f7150208940c5871b094e0ec407089b716de27dc2cd804100661f2c59282fd12b20ce4467438996f62c7431b88190cf61c9c4e78d170e761cf40d28965039a05e451b43439db6070e77983c6824f2de4557873d0e76229c0bb869918a60a3c50e88d318290296052846716f60d0c74f824916e2119c052834304860ee45b78a270f022c3c5d081c30e5a0e2404c8ad50e761cf45c881270d2a10421c4cb79008210b42208a2707c60e243a883e5999a2eda0e1c467014a0d0c12188b3068e09f40e18b7886871e045138b0f174230147aa839d00ae025c5b780b91032017c3d18bad0e761cf43288342814b09243c08b71014a048445383e487730ed41dc8f6c87cb1cb45bc8cf3014a098e2338b7b01b62d7402f8445012e0ba45138781161e2e8460289630c02138a052cb71014a09860c58ad4814b229c51387811616) (ReplayFast.packedGroup 6 0x914117860c839f2de44ef8a1d143e0a6444d8a86835b054c25c81ac81932de444e8b7b158a219c5088aaf1dba14c474188631e02073c0f08c79019235c2293cb7916e22dbc1fdc5df16f6277c7ad412187f6048228ecfa90b4a2d1228cc01716ea00745028bcf16f914563cb894d0e7d095e17480970022095c4664121926a0482282cf35003238ca079c43301e5138e166881f0365136602c8a7c89ab37e46af84890032182c1448c47080909ee13d8b7a80f737e4690885b0dca01ec5b7427b84f62fb463644cf8b0e341225fc1770c850ea67ce833917f20ea21e3cedb0bfa34541e38ec11a0209ec5c644839e9234d45ab44258906236208bc62b022d0dce1b98f2086f724ec7b4416b9a6e0dbc1bd81290d5d01ee03d816b084912865bc8867157e2502246ca1319150c367cf830c89073b6c141c283080911a618185a4888332041e78b33108a2362212cdf91a3e30b45de43c39f961fba1d6cfc30fe50e4e3f9839287533f0c7d78c090727096c1c9402980522dda1c9c13310a10d6e79a8ce91c6501a61ad8b5b00d10bf67ce82fc87133b6c45f8f1d17b50dee3358f4d0a390dbe7a5880486732e3c46a430d971e3ed2181c3c311a90bf61e18fb485f73cec7a842f79e72231a16acf391ea103ce079888285033fdc46b425b9fee149a099cff70265094e2b48d7e847b34cc5bf4011802217ca11cc5db16f1089e41e8740819b03345bd41f190d62dda070c0e113b1063e45584d881c311244d84069875a3972014c8a700d202dc0708a111aa600a40278b7b04e2089c0f8806902271cb45bc842d00820d1c56686c515be37dc0c5873d08d2044c0c74029809e2dec138822701c20e8c0348acd10fa0e8449789f11e5600a4116c23b13fe1f0420980990ca5089e5bd80e116ea2844027815b82b603aa0fbca11154e2b1c55141f196e20384205412796f23b1409340e180d2038402781eb8b0e0e8a070c04f0746013c070818796f608b43d240e196f601a40c38891163a013c5bc842d06a2010427380490ea203840eec87d14222b344f8890113ca23fc48e8b6b125e26945474187830e06ee5bd8cbf16e1061e0c38b7b009e06665bf89330f02249a0c3cb791a0e01a2024cd4303e611d443c402980520122034c069009e3e045bd406980d21cec027817398d62dea034c411009e01a4058cb750eee2dec64380b082b7321c43d406980d2015c02787eb031213fc1748b7b02e61cec54b815b10f621d45a4877f06ea026468e4173833230c45818173030d066602780690fd62dec0cc898116f50666027892f05d2015c5bc84e7008206241a4837b03ba061c05c81131b1e0f820c3cccf009d05ce73c887482b71a244fa873b152e1cf435e89b680d32dec027896f1b2e013c3d48b71031201a43bb8b75094201641d04069809e01a464380b10e322b3475d406996ea3c5c7638b7910ae1ea46d58bc3009e24bc38d8d23089228043c78b7105f22dfc71c85fd17b6147c1748b511c1e1b2c59b8edb1fee16947ab8dbf10b617fc7678bff1dc623141218d3700d23c8479d8f4f191a16f40ad8c7f171e0c320adcdbf16ea383c59b88411932357c244801909c502c645188750725018e76d8d37030e35f2030c93b1571013e03080b1091a2dec0588689033201843c08b0b142605cc0ad806316e2010402784e7016215bc49d89f90026038453a8631159a1d444f282fb123a229c24c419982b6013c030878100c602c42b7801303e611cc23a8425048505ce03082310161056e5bc80b100c22dec11840b18f52013c0b9806300c21e046258b7b1eee15bc49d8259002621643da8b79016627cc23183b1070a34f45b88b790082139c04b82e908a20f8c0588bf502b60bf2058cb790162135423e80df06f905e67628b791db61a84761417396f62dd47bb806180c21ea2093cecf090501860308127009e2dfc232855916e2062403180b316e2139c5bf8f150b96118c7a3412796fe2de444a8127076a052c34680a0824f01840938b7f009e11942ac802e824f2dec031804f16f20662050cb7914062dec4338b1d13962abc2fc899f129d01865bd80610486013c03180a11a0e2dfa070c029060502865bc806112de272c4fc86891126270c49e876880c32dec031806116ea2dfc12c80a1009e2dc40c480f70166118c0708b7f08c62dd460381ea81ef2de4093852080c32dec03087770431038675c850480c3013c0318b71166e06243ba81f1016606ec5bf80a100c207dc76d8e391b562f0c69b835b14022d440bc847f0bfa3bcc11e87db01c216947cc8f571fee3cb450880f7114e1d2428a8acd1b7e03d47638d2308a227ac4fb8ecf006634e47718f3f0b0a21fc4698ba71de239640528c8d07860c3463f8d891abe20e4706855d012e05cc1f141f7809e20445088777057a02c40498c9d073603d44fe88ef0b8d07c65bc89cb0eea02840708b790302219c58e8b01113a28443bb8aaf1a1e24f449c80f50ede2ed41298acb006501865bd896f00c21ddc112406180c6013c0f88b7901663b1c5b88189166e06ec767806303e22de411e8ec71c7236ac5e18d3706b628045b88b3716a21dd45bf817908fe17f45ed81f71db6345469c8ee301c216947cc804f180e02847ab81891fee3cb450880f7159a14544538d2319f636fc4f589f700c200cc2c28f3f174e))) (q (q (ReplayFast.packedGroup 6 0x152c1fb85b6822f3c5c690884f16e62ddc0278df908661ea46d58449161a08ac02e8b7109ce2b3413c8f7716de258c28b8fa912fe284471c867b12de16947cc8f2d1dba07cc3ea853b1db60f747068ea3159e045c09d818f0e7a2eac51e8e270d5e177476382e503c239c468f8f750b860f1c30585131abe2bac79a88d908b60b441b783a8822f1ea45b88acd114e28445b7867b12de08ac02e8c4915da138c1e681170e76335c4ce8a3f154912fe18d8238884b312425f829884a708ac26084d308ea11cc3d48b71031201742738f7716de258c59a85170cf625bc4e7818f18922bb42718e8909da01144f487110b6e109c77282bd196e01fc12984250349045e5b789cf053205dc08b44e3959a229c5088b6f0cf625bc4e78d45087e391468289eb066a1c6444b443f914e27dc07a43f5931e052213ccb7b16e62ddc1fa87a904562ddc02e822396de2dc44bf84e70312258c5b88b75012e0ba413c82690aba150444c82230a9608cc227843f0b1d0fd65b7893b0456017411ec71b12c608f43d4897e85872dc40fa83f502a20b0a212c15309c509ee64083cf04f6109226dcdaf09b508ae5b78b7b139e142c6648a11159a229c4b78b77176e258c33d8b931e561f4c0fb823b155a18ac49e878b1c8a11144b28723138602644fb89eb15da349401989990f9a08ac1f5452f9c72136e41f8ce1163113166968b5c847b2dd410084da81c32dfc5088b2d01c22b3411d8aa314da28ec262823d148230fa285cb7b0a162dfc6a78b770a3f1e543cb896f1839142e5bd8b7716de19ec5ba820116e6284402e8507959a229c3d48963172636445db87d304762dc46968b5d1952136e2ae88f488833c5c22044d19db6134426d8f1d1679123e18182fd08d30a041e1813307bd0c361868f990b4a11a41e185150a150dc633e8e3680db2dcc2ae8097188a0e7c1f1887f1e7e059c1b8848f00da009a25cc4bb19da141a220c4b902de1102289cedb06e512e678b8b7b19023c3c220cedb088112c67108f1d097112862508f1d0961142e2858fbf0a260f7a28ecb7312b627b212dcfc304b50f0e7e183c28a2b3e7447445139f96144a140cfcb0501142e7e586608a0f30ec17b44f18a3e0bda26dcf251185134661d88c2897730ec46244b990863152258c8431e45128672c8f22891b017421ccb7915f610e465d8ac11251094e624825281c314545bf4011801e0042034c0691b7e202463280e116e50f762fe8bbb0711038673f8b5b01c10c8e49d8a1b16120552034c06916e508e6226805706922f7a0fcc97f0539078669081c996e636fc0e4405d80ba080c5bc8b6f13aa07845bf820116ea2ddc33d8b7b10ce07e4557889d019218841478aed02ee390448888db1d6e2e7476941f996de2ddc0fc8b7b16f2219c4ea8aaf15ee188405241f996de2dec02e81e116fe2ddc0a3820116ea080c4b78b791126275411c88670cf62abc57b8a110a422b3461186210e7624f43218e4111a62f5a0f0cb7716f60174101856f1eee3dfa0e4cb371a2105e62468b7e80bb2ddc02e8b7f16f2284c4118179035b322c4a8852a82f32de44498b6f13aa2dcc5bb805d02d72dfc11c8823142619ec5ba8a8b16f616d449d868710ce3e1431988c909c2263c36f876b02d2236c469850a824f2dfc5968a13161224cc39440f3966e2dc2064ca1f1b3101765bc889d16de01745bd8867155e1884050405d96de2dec0648b7900ba03362c3872c81932de44338aaf09d6277c57b8b77014b225472285d71a0a236c39d871e80f31cf44508a9a80bb2de45b7852f00ba0324557855b16f6219c4ef889501e62dbc5bc8b7b13be219c064805d0a5e03345bc8b6f0a5e017444a80a516f62de4557886709d622544ef8b09128601e2052c3b5014903ce1da8a5b142207e4781899516f5033651681cf0dc20f7476940c980ba14bc5bb8b6f16ea0ed45088b7916f6219c4ef8323121e244444a8aaf09e213ac0648147134215344a78d9902ed03265bd8821019a1e3458486931ac62bb426d40a596f22dec4338aaf1342153456481e10b9d01e65bc8b7b10ce24ec0e4405d8a5e2ddc2938b7916de2abc5088b730e5a22540c483b516f6219c4ef805d0aba296c68181f9129e18cc49d83bf0c1a12e40e680790cda134202ecf1716f201743508edb1d8a34844278df901e610cc5b78b7b094236ac2248b0d1d5622fc28f84b11e5a22544ef8aaf16ea1b747008e0d1c2e3d240bc82f71a2a2ddc5668ac5035a3e642938b73166e16947d48e391a023b3c09380a51e42116c79a88d11b7e216c3728d1f198e3be446c8d291f860e4c28e8f9d02d60dbc7a180c912a61552113cb6f080501765088b79155e14bc293822709622dcc5ba855d076a23d402e889d19e112c65b78b7708072e4c5bd40c996f22dec4ef88670cda2844557889d1eb6188429885e3028a05640648d98844f14bc5b98b7716f62dbc5bc872d16f2277c44e8aaf10ce188414788251422141c33d8057088e0d742018c3510fe12c46248aed159a12ec46f82268807219c5888a6f1a1d095e5398402819b2dec49d80cc80f311d4239871116f60ed42ae801100f2296c772825700fe2d1c4f041ad96f6284c49d8f0681930cd45b981891076312412985dd0e0606b4064452f96ee091607b8b7a83c32de45bd89df10ce2abc562876f090a) (ReplayFast.packedGroup 6 0x1d34465859303e20dea01dc9370592062401d41cb96f624ec00b81ff16ea063c0438a1311922244584820302a60544681891704a6072c161c2311871072e3448b7b1612284c5238a6f1e2624ec5ba88c902420b24642851905ba079c4c781f903961d3455e89c506ce20dc50c4203831e0484164820317c20b1c12a42038b3a24ac101856e84a7080c10083fe807700ec0fc41ff81162dea0fcc2c90312170c1d2408b927604d2043c18f02420b245b3840d08360ed45bf8b7b1436322c5ba803d005a382c3448983187228bc0148151190a0a742a682c2807b2d9c1da8b7f1436322c5ba8b7b07660e1c0ff81610ce1005e5a3808716fe063c01e80170f122dea01ecd0716f1005e0c780b90cf6005c0438b7f09f6094c5bd4017807a1a2c34689a3002e2dd459c808716fe022c38c887d14ca2abc5bd8b39136a269c4d7818f1122191c4c78aab0b0e063c788403d859206245bc8c3909ce10b402083d5007a24dc68d829c810f005c5ba832316f5005e00b82d080df25bc03787f8802f229c00b818f190607e40438b7a83f30b240c48b7903f2054463d41f996f230e40fc408792de1744295401793e2063c09082c9002e006c00e82e516c232142a6887d010e2dec4488acd114e068c1fa42c7892200a2043c54d09fe063c1af835d02420b240c48b6102a6053404382c709d2139c521850e858f0b1c2c38f60810f02f404383c105ab049c5bd42c7858e2dfa014cb79008230e401482c909ce06240db893716c20b461008a2f16fd094e5bb8b790d1626d474e852a81cb22ac34689b904ba04fc09d868d115626dc22889b9070a050c5a583350086050c09d868d066a177413f813b0d1a22ac4dc838502860cd429587a902f22d6412980e484ff3cac566404396ea010c1748d870d4e1362021c68d028604ec19a88ab16ea0ba46c3805914221ea4566833301d62dc4430827f00860b240c4875d0d2e06fc1148ad284bb2de448642538d5218fa072cb7104a6010407241499562068204dc09b18d209742a68148858f251c25942c396fe1ca4392820305133a8c597851884f332043658278850b010c020828481e737e407942838eae2dc213dcb79157e290c2a9870b06b1096e5bc889d04b50486014818e81e70484079848284f337e4796827a84b72dec4e5825a824337e47a481210905096e5bc8867129d06865b882c90341094e5b88189022108e62e5847c8343333409b84cc805b0d940d0802c841f1cdc5f886ea83c302dc078411196e20b245bc804109ce172c5f58111035d07266668137020e185c5b1875116e213340a886ea831f2ddc009822680f72cf4796807a82cb274421683b0805300a45b9411786e21b5c719407b80f605947968f1716f62bac16a85050d5d044623e83e080f73c5c5ff8b3d1e2e2dec57582d506b6168a02eceb507f20bea009cb7700262dfc02e80619eee2dea02ecb770f522dec115805d16e625fc5ba8b6f00262dfc5bb805f127615bc02288c904060042027cedb1de61342008c01111ea07f41c3404596fe284c5b7893b161225bc5fe806080633c5c2898f350881004e5bd822b008a2ddc5b780310026313c6ac8733099d004e0888e0d0456011471c8d21109e2ddc5b9804f1bf210cc6d5844917762c342fe8b71166e00c40c4896f1b7e216c26d87db0b0e2dbc38d893d139e169433d8f5700263cb42638a11087e090c6a288a7159a0cd42958d3713d62a942ee863f1d8e01ec7438aa7155a2e0440a8b6d0cfa1a7c2cd8657096212ec5758b25191a19fc08b8b71166e36ac115805d1a4210146be8c47047221fc47c832914d5045e2508f3519020ce47cc8f2d05fa096c1ef8133075a3efc28a8f1f11c904461158b7316e20624100804516e600c41158b7712de161c5b7871b127a258c4e7867b142210fc6a28acd066a0ba422889eb0c7e3a1c036403196ee1ea4115804516e62dc402e897f16de08ac5bb896303122dd4100855d0a32273c33d8587098e35141cf803104d101165bd804504022dd45b78f1718ba01141008b7516e608341078203045601745b88111022e07842db4117808a142471c82011a42213c5bb8b73009e37e42198dab089230dc2fe8bbb0fb608ac106805d041e2dc40888fa916ea11f45668a110b8a062459b84e712fe25bc7bb8b6f0cf638345f282030b4a3e6479681f309ba3b6c1a1896315da13cc27e84f10a8a36fc0e48ea304ae18f408b8e4f061e0a2468f85131e6a0bec22d88d1031e34dc14188d91dd634a412d885102660eb47df8b2b079e0dbc7ab84ed058507865b78b770cf62bb408b418f96ee2f2c19a82c6822f01741528e8909c501165bd8b7304562ddc3d48b71031201744bf82791eee2dbc4b18b350a2e19ec45389cf01222b34508896f1e2e045c239847509a613041298e270d5e063c0228acd04f208ac5b789630a2e05bc17284c11c723484427804f1bf210cc3d48dab08922c342fe8bbb00ba2dc42738fa912fe19ec2d28f991e5a04ec152873d175616dc2ee8ec70126170c5ed8b8d053a3dd4300855d1c1a2b3c0f08d011a3e2ffc1b88aeb1e6a116c16888d11a52096c4288133075a3efc595836f11b2357c25f8eda808b31242128aed0e76335c27185dd02a601144f484271225063e1158b71031201742738517147a2f5c751887f18c2150437d8cef1cb6)) (q (ReplayFast.packedGroup 6 0x35a42538edb1c7214bc7968d230cae2cf462b804f09aa3c5c22c845f022e01a45d388e300ba3bac18640f1914e092a05ccb731422102c5db80eb098a2dc204ecb75003b2dec205896f003a2dc204dcb7b002e09ec6a740878fd608ac3968b7900820b24043842d03c1021e5088b7b010e24e449e8b68810f1cb45bc822b05921a3c03e804116f601e41d8407b96e608ac5b882c900e205440c58149029d01760e181211b7e017403d83730b02315a040c2c90d1e044203cc385139e1a5a038cb7102a23c62037c1b11372270405c8cb880d33cb401840638aa2324a00ecacd142208ac3968e85176e2de45b98cd31a5a2d745088b73003a03c44fc88a7002e04841008acd0f522dc4164825f0a9a2dec121803b00d203ac56f8bb70fa601bc03c8d2d199a04dc0bb824d085a02043a88d1914ee330c38987dd15060b9420a841b013a01c44c789790bea2474485401d914e2dec00e8111125e27c43c4803b13862de41c28a110c2e2dc40408041020e0f9200ec017003a15741da806280d301a46b9407996f2021c034caaf127a24e406480790531018e04b84450c01007600b855d1e5a2dec42682831b7e2dcc45384890242157c1008df91eae03d4121839f1a6e3d540a5896316a2025c174851d1db62de47638f171a46026c586885700d217c47a48f751a2a3b045758c8d0cfe007476d8f2d0912157c2d28e391a022cf47198f3519023e64031409b93e204e200ec0170aba00741cf8b67077a0eec0b287a901362dc2088cccf16f503c65b987eb05d22b3445380f1002e08041648b7b14221ea42908d91154a2de401d84e7031204dc5c080f50eba0a74228855d1ca206fc40940f1802e048410087350e761cf40888b7316e2097c6968b7b0a9a05dc50880870082229c56681650d8a13342e0824d053a11ec3ee80f1016e1c6a00bc8a7002e03960728a6d16fd03961468b7a802f2dec09887a916e2005c1498013039232444b7843b01ca2dca149c8a7041e0a4c5b8801701c10a4e453820f04f200ea088c73505922dc204dca21022101c6038809a83f307e45b8423997f608e208bc1170a2503ce09080f2850b36fc0908cda850736fc0908df90dc5018e031848e84f71fec5bf427999d62dfa12dc063005d083e1ca8b7e839324ec5bf413194362dfa045c79516fd021e5bc8aaf04b501be1158aa3153234b463340638116018c115815314362dcc0a48bb680c72dec49d85ad01162ddc0438b7316ea2ddc037808100c62dd45bd808b04560e341c582431ca1021e6758b7080c72cdc0458b7b14362c247418ec71e2e38e40908df916ee01bc45981311b562f0c219878f0bfa2dd42af8e0f12762de40408d691a4611245678d0117fe2db47ab822b10ae2f6c7cc8edb04862cf46df8d3718ae018c25c8b5106e2238c5d3805d04f23234043808b04560b2413d8b7b14362c247418b79008224ec03788b316ee2dd40408d690d2e01f40988eef09120da40e48e68810f193c186406f80de333404588a719e501be5bd8b090116286c1158e8316f2010413d837d15063d9c0378e8d16e501be0438b7b1612022c50d822b1d062de4020827b06fa1d445bd8b090116286c5418a451ece08ac7418b7900822ddc49d88a716e605240a881c9082a2a1420d82d701be2b3454c8f2b1a5a1e5c0d7849b129201ba0e4cb7701162dcc453822b16f6286c5848e8316f20104164827b127635a434b823704d1021e5bd8b090116286c1158e8316f2010413d837d150629143a8810705922ddc5ba893b114e2dcc0a48151010e35a45f881c8810f08ac020820f1986021a13dc08b16f624ec50d8b091d062de4115842d13a20ec45bb885881172ddc5bd827b16ea022a13dc03b04f6229c5bb806116ee21641ca80970aba2dcc174820102722d9213dcb7716de06aa09cc25908a222d4026805108c604e2043c0b708f63aca01dcb770fd6005e5bb8b73031e0624043801716fe051c2c38b7b007622cc1a883650102108451c835d16f22dd414289f904f601d61e580990c8a01d44c7891f0b6e1f9401781691d462844299427b96f600ec1a88b791396021c00b8b7f0b0e28e459a808116ea101c01483651166063c44882c90312043c5ac891f0b6e1f940a6848d040700bc76e81691d46155c13d87b70506080c1498cb7104a1bca142c35116f2272c5bf858714722cd4203802906ca1084459818f037b22440c48b59123e16dc3f2814d005e3b742ab827b050607a40df81bd0bd5080e5bc89cb050a1ac455d82928077005c5bf818f16b2063c01d814d0406094e3d488608407005c5bf80870b0e00ec23a802f0aae083429e854b16f63b7459a818f16f2272c10181cb996e10a4507403b831e2dec01d842d070a229c562801716fe021c2c3803b039616dc0178551031e10a42188557196e3a8c3ea8b75052e0b5c2168b79070a2dec0a38203098608c65668a110a5628f449e868b0c85080e5bc818f03e32dec448818914221ea455785111a0632f20e5c71d031d00ee0c7801716fe161c0438a0e805313941654017824207fc5ba818f16f624ec0e5854d04a6005c0a885bf058d005e0ff8b75002e063c5bd893b0396153412988c90a3222445098081010e0b2448b8689005207fc5ba8017031e021c5bd893b1192245c1614029853a00ec1188b79005210b4681824d0eb2) (ReplayFast.packedGroup 6 0x273c05c422b818e032c14b4053874e08ac5c4402b8056014c2b28b371b791106453842e84573bbc1158ef0874f3bc477783a717e503de43e80f6886719d431487790d450e965b78d23074910be4e08c21136d10965c38b7a882b030c1e8440585622ee415443f9927617321fbcb71057e1d721fac47b02190fce55b8aa487df2dfc10a846a87cb113436843dd96e21c3c558874e874b2d44186434196f60e943cd433f88c20cfa185c46106150b3e23082ce83b311840ec409b88c20d0404d431588c20d0418a400f868211840074323868211841918e3e80a711841a08052805711841a0802a861b11841a0830c842311841a0821087b7035c44043d981ae21ca1e9c19703360a5a184c2b1178a0aca172cb2f16120c2205fcb7105ca309c05f43d185760c02133cb750ac6059c1334359920e0d6414c43cf833a0f3616f82b087970d042308dbf00a50cee434833b0b61085e3bd878116ea085c16f82b2877b030c15d858b06010d66584885d1489035e2308359079636f45ad83bd01ad0f2e18580d6877b0b3c0ec43b3816a0b8c1d9439f816a0e7a062c0c5018626e211fcb7b10d208fa1d2cc1b0a710cc60ce818f85c6063a184ca1305a10c1e16f83a4842721543d8421186620c2418342078422084c14b4205840a081c14b43b3857e061415643ad88f603a21bdcb750f8e0dea1d5c2e302110ea617183a5833a0aa20a0c2e102810e7e15f81f6872b18a4391438d85522f54157438b85fe2dd21c3c9c913ae00ca1bfc85f0fc502f605e80c112ad0dee38b87ba86e708541a1436f96de16544c785d90a850da616f82b486cf05340b1876486bf2c744338a4686b70a8424a88711211001e525800714890bfe32287c9036306c461582fe8687030c195433d96161c9219cc80f042a20ec5ba41b5836a24da19bc0cf12590cae16f82bf030a0ad204dc09b1c25014e0298dec801f003c6e14323862a0cf4715431581360ce470a409b81360cdc6ff409b80a60cac6f7405380560c8c6ec402b801e0c546e2400f861a026c6d8400d801e00341528053094600aa198c33106850c1e1988d3b060e211a186c331061a197a06bc0d71bc90d6606b8de2868734ec18641d983b23732185c1d91b95035e0ec80d71b9d0b3e1858db283b30d0c0ec845708860b3c4294343861636da19fc30b1b690cf670883399bf60cde6f5832b9baa0c8e6e08315813636b2186cd51060d026e33283ef0136367a185c30b08aa0b3c1ec430b8136368a183c3d10136368209cc2bd02710c1615d810a86030aac5ec82ae85ff1efc5ba42e58ece2dc20ebc1d716e50b4657a8b7e859f10bc18a8d551a9a352c1ed83151aaa0c246a58d4d1aae1b6469b8d3b1a4e0cfc165cd0b01a23432163c1fb05c20ad2161cb7f165e1e341124293860a160c2d0428d85e60a72142c0cf0b160ad2141c5b9153109ee0c982b90561099639887390531097e10f821d052d096e0c982aa81af096c06b809b1b4d096e6dd8db906560cf46bc844308ae076604d8da483ab2dcc0ea80a703b109065bf893b0bcd08e60b480990f660992115c3ab122a2de2112cb7f15e2314457c40bf8ec22dc205dc0bb017e0a5a0fcc2ab056a2fbc40741f785c6061408341df96e6077c5e8849c83c32f9c15541b18f862dd20c7c2ad17c60aa20b6c7351541052e38582a082931e4c3c8829882830854154413d9202310c47f40f381e62dea09cc9510f2619d4311412585c60aca090c2c50f0a1c1437f4117857608241574111858a1c1439886fe821707ec159410785662fa415640f7915a2b3447f40f3848225b424040df888e114c05cc92f137902be58786370f3902765198a350531026e6cd8d9d033e2dca005ca0d0015001e44380068007212c00140878e56001a040c6f9000501f6331800680f7197400340798c3a000a038c613000d01be307800680d3172400140098b320022002c33700090006185800080c70c1c000405d86020002027c2ff000100ee0b68004803b05040004017827a0002006c001001a000a009cb7716f6005c00e80130431005e009868d0d1600ec5bd40138026005a01dc013075d0076045801396f600ec5bb801d00263e045bc804f069e063c5b98ccf13ce08941628f58809f2ddc3f5818f0076004c5bb8f8116f2010400e84e705922dcc0c48bb301020e143d48a76802700ec0098b7701ed004e01d8013114e01745bb8b59003a2dcc6c98b7103120b242bd8c070ae20104273807115c608e405981af03ca3d6423181e905ae0c3c027847b00fa023434783f300f201bc05780911b0224f414580df06fe1da453f405d96ee1ea45bb801d16e62dc40c4801305920174031803b04862dda031c069059e25fc0388ae30082139c11c80b31eb206bc2db8463061e32cc12d829d038e0714085806280d32ddc01d80f680bb2d64009404f96e224dc0fc403b96ee00ec00ecb43003a1a2c5bd8124803b2dec00e8243045610b40788b71008202e45b988a7010e2dec3968acd12de01ec3628f2b053a3a3415e8c9e803b026c0908df9003a383407883d3159e0a0c586822b16e63e645b88b37008236ac05c82851b7e229c04e808716f634dc5a88b591d9203cc22e872d14222b3411d8bb70fa625bc0fb807b1d8e1b147958177155a182c14e8ce517b63a340b28107170a128c7ab843f199e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc0c787a6884f2dc45b9840585720824297418f819e063a1f1c87f07c50fce15c84b8875300ac5b784c1096a132426584c707520fcc5b984fd080a28a4213440596e60fcc27e83a900562dbc26084b50992132c2638b79080a2dd40598437084f229c1f98c82880b00ac5b784b509921a445b988a707e60ea4566855d1b162cfc04b82e90c9a2dc453f8ce3059212ec49143338d020a642fb833288031c0438a875487e70ea40158b6f0996131c1f98b7305c50fce104840487b30ed42168336877f219452743a995e600ac5b783bf16e22dfc51383a90992132c56687970f2a295c5bf83bf07521e543cb802b19a90ea61d4820b05ca07ec5ba43a996e200ac5b782bf09960ea21dfcc9516fe0efc0fd848116e90efe0158b6f09960aec1d4c4c708b500ae015867b00560344263833116e50c9e0fd845516e90b6e64e83f885b3126c5ba421390da084a0fcc89507e5078616f8b74826b18ac132412b8ba601ea06ec0cf0751011e433860c80572dcc0158b711562229c02384c7159a284455287390e62117c65440478fd600ae263812b0056011c664861b01a20372023c02b1276132c2638b75008e034433d81410a1e249a023c02b0256186a015c4c716fe00ac02380dd8cf6096a023c12b01ba24bc7968939127a2dfc49f813500563d5c7cc84c1096a132c2638acd04b600bc5088335167615642d288a712e22a9407a8aad154e2abc5bc8ec705720b6c76d8d3f173227dc4f58d370cae2dcc0238df90eea206410481f8808f0f6c6d582cf03b2141470288830faa383470d8e3111162234108847b09fe380470b8e2d1c9210f43338ee7111e2dfc01785591f52170c5c68c6d1dfa18ec6d582cf03b214147028e1b1c62084423d84ff1c02385c7168e49087a199c7738b370b862e3477e8d7b008e20a42848b40828319ec0a0413596ea2dfc26084c704020efc06ec12b0056131c5bf871b04b500ae5b98acd098e2dfc16c893f025624bc50881e1127a24e419a813509821f5401782db10923b1c70680d1114e03d44f58aa5155a2a9c4fb8657096a34fc69b8211067e07641ec888512e211ec27f84c901ba34842ac8b3b064e2e6431e8dab0056380c2828e0708fe222c4468e171c5a392421e86671db63b9c4478b790b4a3ea47968f571f322cdc15c85c318da2e3477e8d7b1182230c5d388d1008e36fc04d42d996fe04ac263871b03c32efc28a41358982131c5ba8135127e1f5209acb7516fe04ac263871b042a2efc13d412b8a6224ec06785310256131c09a825b199104be105878d0a1504ae0678b750256131c26582b903c104ae33d812b1a9e14c449d853102562c2450d872916e62dd4298856708022b3450d87970f2a16e44b8820b019e112a095c67b076a14c449d8b75098e13045c984f70a92152c2ae8201025e229c5b98acd0a62286c5ba80cf096a132426384f309fa2c4c09584c70a622dd4067848305b104be1da853115de229c3cb8d7516f22dd406784c10992131c378842b084e157427b854916e6082c0974545958a26ca29cc5b90a3914c6298853396fe0822298cb7f09962dcc15c852f85c60a12235c25f08d614ea28ec85d143a23ea28cc7f316bd139631b84e4879f07ec1e74515841209ea1a0c34101e5144664e89f51385143e105850b85720aaa271c82f104e2e2a26ac4e30531109642e8424859724bc4f889be81bb037453f402b89aa0b2c01543cb89aa0b2c1e5409b8596135404d43158596135418a400f8596003a191c2cb09aa0c8a108c2cb0421142626a856487b713541ed40d789aa035c6c1450589aa37ca27fc4d51be113964ef8a9e89c715a438c8a60801b00e400644db93f2339a1ecc4d51be60f6226ccb7b125e273c3b844d59bce082c6f444b39f7e3cd47d78f4b096513465388c72874b16341d2438d85c2033c1c644cf85c2064c15f80b50b120ad21d2c0cf060d0c36165830d0749126e04b849a898b2dec4ef86370c190c3618682111005130e2c58460897f299c6208a6884b70ae4104825a8273026404b813916e912ee0688cfc897308242c5845a896731fc7ce410b8572042a053c0a70e7d0c260fd8308875b2dbc5f583ac814f30cc394403b814e00ec0d944ad85be0aa2003c007010e0a821b4c2b906d1129e5bf89470e7d12763368819101d08be1c2842d13720baa079c0f316f502a65ba82e104d602a432c40f3845e03ca1a0cb7b130a0d0224dc2e10cb112460b4826c891f0ae45b8448d913a1822241c265066a2dc45b982b906010b1e45384ac84eb09bc13a860683b3076466240818572033c0c982c680f301e404082988903289c22a431986321e6223dcdab088e32b2156c0c3057e07860f082ac88d72cec2ac8a6086d307ec1b4418d96e217640c6434190ca0d020c6c18d017d118615d80c30555117e0678330829322bc458814888b70aac5df82b088b316242db853a80f71eac03d86aa88af0aec17fc209056904f65ba82ff093212543e787170f76297c52e813c86170c2c6ef41d983b2378219cc7830e6a205c19c445596fe082c5fb44538b1a0aec061819d06d10dfe49d8c7485cb0b945bf4373942a0dfa1b3c58b06e5060e0c1836688931dfc32086251241111e19f880a806700cc2ca88270925015602a875e8887033c05a80d101722dba217cb1b0e8d0e9e2c5842e8173) (ReplayFast.packedGroup 6 0xf0624b8cd681830b8c06043a990ca13421d3cab114220e9a184cabd06110e9e3858a730c21052e4c78a4b1642052a1c1cabf0e0e2894257428b85d22dd2143c28b050e0a720c1c20d030502fe5ad80c480df17642a1806f017d0dbe1b785950c66304211fcb1d047d0d6e2c480b5033a0b8c22b426d963a1c246448637103205a4238826c86331fc454c431590022a620d8c1b116e90b464c78a46857b285c38c8a68831f224c5ba8775031d0ab662684c485570ea406a428582be026c78d41c183822dc2114c589039107be3c682d0836b097c04f418f93f220ec1c5849506b617d424c409f816a027a0b7c193055905564d18c150531046e0c9825b177e0ac2004c3a9001102f610482b904560fda04fc2bf030a0fda042c211100d00d60c283cc8013027c5668009031e22547298b9c8013021456680d5013e2dc45bc818f045200245848a1b02aa36445b98bd1006a3a42004c09f159a02140c781ef045205bc06a80090179030612f8284817b0af45bc8b71082234b45b984f50a022f4408d80c1017a1f9454283c1170a1e64245802e82372dc427682c9057a10b402080e9036a046c744854f0a920f044ab820d0f7908a60c78acd013e333c34581ee831f08245b88085057e2b3400488a7016a0aac6fb416f831e05ba0f7c4811b21063e0428acd013e00245b88209037211840c741d38eea12720abc185056102160ab8084838b0614202415782ae2dc456683f3031f34b46c8415796de06e404f4009898e00241d3809f159a055c5cd88951ca5057e6fc83151a3e07bc0c74157959a25da01acb7502be2dca004c47b16de2de41d3809f01aa00245b882c908221cec6968b7317a213d424082bd02ae365c2b98c01038a11ec5b78b79013e0e9c208873b01aa2dcc5b8848102ae365c600857309ea2f44696873d001211040da841d006a39920e2cb750ab6057c100838304da07140e989dd12d605344ab8969052d06d65b7842d057a2dc4164804117e2039c5b1811b1d12255c3f28483170a0a5c114831903690e0e5bc88f107063362241c54f0a9214fa240c73b0a720cd223dc3a702df2e4c04f415f91660d4c1a6851d066a0af44ab896081e705bc0af80f288832c245988cb4874f027c5b883a716de1102200ca2b0efa100223bc20909850c2e185850483b3076428244599bba13fa13ac27516e90f662c583d888ab11645bf414181a20502229c215099d02062c680808813300c5bf43eb83f6114a1b4ca2d08ed06462728b7a80f301a403c400d83220032191c7091d0503566eb8a1106460354730432396f22dcc1918b71013e03546678041159a3a5c1918b71013e3a4a191c0d5010b027c042430993c6303a112c18506d1063e191866881ab03545b88b73030a063c0e8c2df05720c220c7cb7516e62dc40c280d50812063a06ac09f03a22dc4220809f03a2027c5b78b7116e6061406a82df074e0ac20e8cb7f165a09020a4c6750cf20a6206acb7316e22dd406a814916de0e7c6644149857206140e889cf0572289c0a483ea83a30744240822481ab2dc406a8b7f08830e7c5b941b993e2110206acb7516e6027c5b789cf16fe2dc456682b903ee0fac0688443115e22c459c897b12ea135406a81b90b650ac615c820905610aae69682aa8897142440643a793e2229c1d3403380662dba21bc9cf0cde144221ac97d12f6298a18fc31f0d5910562268e5a801b032c00643f785c60ad21f1cb1d0a890dee1f18a66864f0e2c1bd82a0850726b430841e185c2042a081c4451c8500d65b883b5199a2b345b98283159a2dc45b983b5199a229445588b31cc607844b48035041a040a141caa3153a28b450e873d066a0af4141820d170a25a40814283876a060c5c28969006b333473181e1057a060c01a829683c30af401a895682070af46b08296818b376c27f40a3999a286c550409f959a027c14181030146030c04f8b7f144e2dc4164832716e6061420a80c50565028e04f8b7f144e2dc408182c9159a229c05a8cf315322dcc1938ccd1a5a0acc05181c516f2070602083f6820f034424640c588120782051cb7f144e2dc41648acd091a22740688a99064e34b40928b72813f1cb40628103038101ae035809f014503165b881030592041c44e89cb018a10ae0fb8b72820f2dc45bc8a11020601041648acd16e6061445380b51546041c66681c50eb90e0e21a838286eb1de41ba4427839a25ca211cccd0c2110662848e0285072dfc5138af30f2e1e545e082828827142441444098b162dfc59785a885872dc415c818513b9040e5b781030e362dc45b7810305862dcc15c840887d70fac4dc4409939e0ec41f5c0d103ed0526597814918c50e5e2848e031c2d0dae5bc803f072e0e02161cb7316fe040c5b782c31ad222c445784e115e50b0e5bf8a2716de2dc415c8327030a229c112c3f901a204920e8cb7f144e2cbc0a4822482072b3474c844b085610642048413083e108c5b88103084e2b3469688a7086d040e5668b7f144e0b0c22a875306d62dcc081820b15e5040e5ba8b6f1986025c1748ba51446042469881d107d609bc08185aa889710ac2c58b7f144e0c9c5b882b908462dcc0c2844b056511565bf8ccd154622c445784e11a9d112e16f843d99922dd221bca11153110ae5b88acd114e10ac2138dfc88572dfc5138a991a5a)) (q (ReplayFast.packedGroup 6 0x2cbc5738ea300462cbc5ba809701a2086c5968689165e2dcc068852916e206242c482c502b205145738ae915ba317c7518c9b0a561d545bc8a5909ce11f452384dd150600245bd406b8b123db2031c8b306a226fa023cb1d008d01765bf809d093d016e5ba877510760e2a02ac0d10cf60aa201cc2970072015201fc70906bd00ee7a089911e85009e0c28124803f163422f4007800e184200ec58d04521c6a00bc5871379000600e8b7305fe000405682a716f607cc0678016803b0bfc0568b79155e22745bd886711be09ca000cb7b00022dfc06580c70b6e033c05a8b6f015a005e47c8f2f0e3500567a08f431666339463782dd007d00063d48a2d00022dec08c893b003a002402e8b73004e005c5bc400181a20c0414d8295053e0a8c0568451002a007403080270f021fb45bc8acd0ffa06cc6538b71012a00ec000801f03562b9456d8ea316de1e543cb8a2d16f6273c0318b7105ba0dac02d8a8302a60fcc16840638c0e018c20d82da80c73a8c22881010555007e5b78a2d0a4a14d428d8aef15c22dec4e780091506076c08083f304aa007c13a400196e22de422881c10082172c05d8321000201741c0837d129208bc751852516f626a42d44027803a2b342608e76803f0b740a982d0802f00541808b7b00c22dd44648a2d003a2b34260816d05562dc4056845105460a7c14a829b003e14d40138101126e0c444ee8313002e11e41b4401f84de249a00ec01f00c60074115402796ea023c292853500d5007600e801f06360a8c14f829b00c2034c013401f803e149475181ab84822dea00fc301053e01845ba82d907ca0074000822a802b02d45b7829f054e007c00a81aa803f0a8c14d8b73003e08aa0c1c46f0305045618b8cf5022a1ab218ec30d100d0406080811507d903166e380c48617284c1e843098326033c097808116e9021e38680870fc21f7c5cb8a4a8597273c16541ef816a2dbc0d5c0cf035505760f7815c84df1ff456b40ad85fe03440678d45054900fe5b88b33109a1abc49b803f13ba1d740a98422807702b401d826e84ef2dd42ae82d882db2ac40b641b391660d246fb40d384de09dc5ba40ad815a034c0d940f981f22dfa183c81f0e6a3572161c69d0d3616ca0b1cb73003f015c5b981630a060db200dc01f00362dc40a8893705850c0620182ff816a2dba167ca4d18522922013c02704dd0b1e24b80f88583015c6b3429385820ad20caca1b0402082c3f3411b8b12046a044c19506aa022213ec1fb04dd08161328569154107e610483bc82f72dc40c281c081ef05ec5bd80f716ea222433d835b16dd05ee33d8b6f06b62dec0e44141889e0a4a07bc1fb0d1a1a2c07b87ff075e2dea07bc0d103261624195814116dd01a61128b74809f251c4f888a9009e270c513804f03f22de445480f704fa0d5c1c2887d13e22b3455284e900d20f2207bc13f009e04ec5d7838503f22de4454887d13e205f407b82c713e221f40fc813f009e04ec5d78b7902fa289c4548b2d128e1634566873911fe2dc45b9836102f60812163ccf3159a333447f890b07321d4409b8b6f054b273c5bd40f7868e03da102c0cf1a5a050c09d833504ca123c092417b84160b3a034c1f9009e04fc09d8baf16f20d5c2c680590bee2dcc19b80cf081a0f5c1d5404f83f222a433c817b00d2013c1c2820481f32cb407c8c330e7d08165b78b7910fa27c45138acd14122a64552890b06920e6427481370ea1013e346867916de01a40bd80d103f22de4454887d13e2251c1528301058e0d44216858d144e2b345048aa512160c741cc84e90d22013c10280dd16e507e64a389f103f222a44e0890c83f327ec4a389f105fe0c0445489c30cf201a45b78acd144e16340fc8b7107662dca180c8a9144e2b344e1806915310bfe454887d13e20bfc5b989fb0b1a27545b780c3165a251c0ce83cd144e11dc39f42ff99e6289c56688b9153205f448542cf8a6e1cfa13ac607007609d2136c2b905fd091e2ef881f0d69081e1858dd103b20b3c47e41d38efa09b2037c06f16e102f60c280bc82e324bc21b4161866a0cca079c13f0781035641d81d2814705c4079409589ce028a041c8310611019e00f801b03d900862108417083e2dcc0fd830716f20d4c1a6836316fe259c2ae8541012a0c1c5bc8353083e105c1a6836312ce28b410388b319e222cc0fd841f06c60c1c5bc8353082e0d344b38a2d040e354c5bd8b7f0aba0d1c2078407084233340108207199a22cc20f8363060e14b2010c5e9170a255c0108acd12de3a142cf8335012e2dcc0b08b7107d21804196832f0626020c18880d500cd0256256830100420254123876286c70d8c2dd8207060e169a1c6c95107290d8e10381fb083e0d8c210840f060e2de41a381fb040e12aa1b1c38d16e20922183c579040f2dcc20f842106c60d941db8207060d1076751855d192d101610584bc86df0dbc5b7414b9562052a1bbcfbf1fea14620b7c58d02dd07be5b982e30ca9075e7be8bd303ad04165b884e7038102a65bf8b2f03dd00960678445076a2dd41708ccb1e06025c012810501520a7219dcb7506ed076e49d8b09139e0cea0aecb73126e0a740ae81da87a706145b94055852e128c1e98054866716e419943f795622a6a1f9cb6f0c66109c24943d196fe2cb425343cd84160f42035c06b04d5) (ReplayFast.packedGroup 6 0xa3c46d80f4809b01340ef40a984922dc40c288a70e5a2de4679826316e209844538b7b16de2dc423380db06ce29b45668adf17221e045b78b710e5a2de40208b0b0d8a06bc6028467187a090c05481bf053e1b7a01bc2bf030a00dc1ec834d018102a63c08b53161e2dd400483e6811f02a45bf405d80ba0b4a042c0bf02a501763f5805d04022dec5ba877701f601763f58b6f013d00960848b7b000e0ed40128895010a3014104808e804b001c5bc805d0049023e3428517134228b42a68ba314aa173a02ec209000e156408483b516f6023c6028685090e01742018102811f001c042cb7502ce0854475405996e236a43b68084804b082c3ba8a8a800f19ec003802516f601642fb86cd096d0166003802516f6023c5ba877501de277c7048059019e111415181b115a21f043668f0d02fa15a40bb826681df2274714408f96f603bc00e8b7b004a047c5bf8627021a17dc60b808f16e20272086cb7b16fe017c02c810c813b02b4112408f8f0200945bd89df0c6e091c35b8615092e0a6404e808e807f285c01f411f804a2dec4ef8e09000e016410a8e55023e0d0c3f5411f9032277c4ae810d964e033a077c0250e59023e5ba8b0f0f0218dc40c829914161c1409082df08e205a413e40659c1e023c5ba404b82b22d6c20c402b9422052a012c10900b219ec0258b7b004a0dd4341844500c900965bd804b004a2dfc015810880cb033c151402b8c6e1dd433d8b79000e20647868307066a162c5b882d71272330c0158e89036a04b2025c06502fa2dd40128b7f0cf604245bc8007103201643668735159a229c4b18b710d8a062c5bd8637139e2e4c0bb89c30aaa1144010804a80e718dc2f040659032042433d802516fe01940ba8b7516f618dc09683dd06cd019633d80071032203c6848ca0804b19ec00388190f02203c0be80250f021b345138072804b01841758781000e20645ba8215021219ec16f880f076a1574077802500ca17d450d810d16ea1e0440c858b0cf6203c0cf82df049209b45b8410d961615743c0867b159a2a245aa8ca1066a0e342248239172904265bd80071b2a239c71a8b7b1b2a27e44738451181a001e08480070f022dfc3ba8b750fee1dfc3be820b0d65042600387f481c729cc167409b813639c202ec56b0c6e20645b88735031a0172047c4190ad901f620c844a80bb2c74508870f15621e743e4821a805705d40bf4007914e2dec0158b710cf60bbc31b89cf0e6a001c35d883b0d8e1b0c14d8b7501c603d44e18cc1083a24ec0bb805d0b160ce41f78a2d03a5001e33d89cf0c6e0bbc02c809100fa00ac5b8800716e2354c508407d96fe07bc08681090c5e04e40ba805c800f19ec4e78e090c6e206458e870f156228441ad879d000e01f468b402b811e22740478b7b139e18dc33d8059023e00ac5b380e30d4a26e4228841b0c96330402e402b96f6023c33d89cf00561aec41d86c70dfa2dd45d8812316fd00ae5bd87d7011e1cb45bd867b0c6e023c08f802b1529047e40c85d5023d00ae5bd89cf0cf602440c2808f05de016427381e31d1237d42c383510b6e13740158379066d078e33d86371032391408f817519522c742fc8322811f229c04785fa81c72d9c4e1408f96f22dec4e7867b011e0f14453881916f618dc02c82ef01c6023e5bd867b139e023c35d883b0d8e1b0c60586fd16ea33040ba805d03c5023e5bd88a71a9e023c5bc867b16f6273c70482ef00b20244154874b011e19ec5bd89cf1c120bbc02c8e451ad224e419a814f0eb6261c31782a685530aa419b858a85532dec4e7867b011e02440c28e1c811f2dec4e7867b011e1aec41d86c70dfa2dd43eb81e3914e048e4e7867b13760d9a047c8a716f22dec3eb808f06a2161c19b408f96f61f5c4e7867b01222de427388190c6e178402c83f901ea2d2415481e703c6265c5ba812307c20d3c1aa88ed11ee132426b84d31422023c23542a996f606245668b7909ce206431b85e10c9a06ba0bfc17f09f1047e4ea867b05de016425286b50d76047c153c0b502190a8e04c83aa853f082c609429b8cee207c2e986b4801300241ff410382063a244ab41ed988e07b2149c575052500965ba8215004a0b84222846c851b06745a64275867a2dfa139c2b317ba0aba079c56101e50216042841284df064c15c82b484cf1644109829884ab2dd404b8a8b17c2099a0a9c15308b236fc18e422f819e0b8c15442299d46156c535421b8542263c1df41d596e6015c17181d48423104c5ad816c83a306140e840ab820a02ac63d4207926e0c7c1f841f38ab20ca420a41db9c1a104a0a0c14108b236fc04241d996f6219c58e82ad0321075e1ed8bc88383081c70340d7840e035a0d9c1d91c0906ae0ec8e068337076406b416d879620a20acc3cb1c05054e1868446828b0c3419f41418422111a094c2c716fd01be0378b6e808f011c5bd41198b1a0c22080c30b16fd03ce173814081a73a8c19d40a7814e2dfa054ca13015101964fc80ac806f00dc0cd835300c902763ba81450e5e1c140794095993a2a92047cb7305de05a40eb4009944e00241764023988e04a4146863c80132dcc0118b75012e002406886890d1619ec346849716de3dfc53d86f516ea1574346858915f9008e5b98acd144e2dd42ae8a8d001332c46558c7d01a21a2429482c5165a))) (q (q (ReplayFast.packedGroup 6 0x2bfc56684350885036e0358d210a26036c719410996ea012c13b855d012e05a41bd4107806a2dfc06b858b16de2dec4e78d4681f30a0464083df05fa03e202bc55900ad035e01a8b7f16e22dcc0c282e30561015e1948b730a060b8c02b844d01ad00d65bd8b7316e22dbc01a8c0516ea0b7c0c28095021500d66028b7503f60ae401a403b96de18dc301803b0d5e138c0d2410596e636fc59b815e82073cd417d8c8d01f71694694830308d103e61e18132807f051401f8b7281ef3c9417b40f5883211fa079c06b0871016e55a805a81df11741c440e78bfa075c1c440e38b1603d2026c04d16e5035e0ea81df12920e3a04dcd2102a60c7420c8e1700d63b040e186e7013502ee05d8b6e81ab2dec5b789cf125e19ec0d28340817325d405c40cd91622dec4e78c9d0c562592062cb7b163a24e421240bf845e01541d840bd819e034445382ca8143162c05040079a4236a418e8e0f1bf2001a05dc5d3152101460658050810b2dd40fd826b046a09ca01ccb73030a0214115803880cf2ce412b402380ce1db401140b781a219ec0fb406b96f601ac10481fb087901ae05b806b16fe2de45098823035a2de44498b6f13aa2dcc05b806b02d502de5b780b716e22de41fd40b796f201ac5bf8b73016e009c0838b7a816f01ac5b981d116ea02ce6648b7a8033122400c40b18b1a08ba02ac2e300a901360c2804c814b0344337839c80d7149c5b78b7b16e602945bc806b019902965bc8867155e13ac4ef8af7112a39140e780a50236009c43780d1017d01ae293806b015f2dcc0e2406b848a149c15c83d308b50166166881f08b5001e68f805905e6001a029c22b0661006600c828700a501666fc8b751c1e157c03540079b5234845b78059000d01ae0358d1e815b060c0f98296813f37e469b81411c02383470b8b751a4205140d98b0d16de3d245ab809f02d9009e15c802681571624198405d85c6031c02e40a9836600da053c1fb05c209ea050c92f0371027e0738c2c813b0b8406784de812b03445e2861a800f18f40b6400396f6001c5bf893b000e2dfc50d8003057e061413a80b5042d02267e18f9d1f5e0c0c1bb404d83ce0b8c026400396e2001c5bf82eb000e2dfc5858a1b15621c3c5258f6700061e1c3c280a714a2025439c835916f5000e5bf83ff0e86000c4a88a5114b209940888094810f286c1fb408585c6058a03fcb7f128e289c07c40739d9e32347718d291cb23f0c79084b3072500fe01f815280e306740cf814e80d7104c0f6821080b72734416842e800f001c02d8589114e0e7c5b8824a80b7001c17180b5022d01265c283d8807f2d6c06240378336220a012c0d71105002e03f8722800f229c00580b7000e28446a9802500122dec138803f006e002c089402580122dec138803f000e0e8c0058acd10fa0e8449789f11e560094116403f96f6001c5ba8a110012056a01bcb710816001e0058007001207aa003c009074600240c38b7b001600fc4488b1d00122de421683510082139c01b80490ea2001c0ee403f837600fc5bd8009033100fe5bc8d07001500de00484fb0745002e005873b001205ca005c411001202c400482f916fe114c3f54009807e2dec5878781006e28b4054819d12761f5c0358c7108ea11cc29b8b7505be002405d82bb0569002601b803f0f022dec5168b0f12760dfc594800916de206417a8637139e345c43281a50b66073400582a10e1a021c057403f8f5202a45b8803716fe11cc23a8c07017900de3d48b71007e016c01b807280b703cc4fc809c806f00fc0798b7113f202b4112803f16fe0ee401f80f316e202a402d836116ea043c41d8775114e27e45bf8025159a23fc43b8871120603dc01b807116e200fc02d8037070a03cc05488a7033a2dfc012836109ce2b340428b75021e20ec3ba89f9120606040c7813d116e22ec071408593f202b4148821d043e11f4152861e80e3145c29d8ea3064e06a403881a7013e1b3c3908b6f0c920e1c15e8160806f2dfc05480f71a8e2dec01b80d480b72dfc01f80f316f2016c1f780ef16f5016e5bc890d007e016c453808516f500fe0548b71007e1e0405080ab08a60222055cb6f015203cc5b8803f0142229c07b8225019e0fe45bd40a1807e01ce5ba8060807f2dfc1718b7101e602a40ce803f16de02d415f809f043a087c03984e701560414059847d04be118c07d84dc80e72de445385210e7a028201fcb7f01e600fc1048b0702060a54039410396e203cc5bf80a905c60674136407381522dc4273881904a22dec03984cc807f206405480f316e2229c07b8b7913aa14cc04f85db16f600fc68b40fb838e0c3c1fa40f3815216245bf878101131f5c5bd405180a20222049c4fd01e50176049839a800f001c02e40ef876a24fc26d4025804a0172042c3e316f1012e1458254801f05146e38085001e012c2b64047963a2c844c78282807f2dbc5bd863713aa00fc02381cd131d00fe5b78b7b032218dc01f8ad881ab2dd45b780d50e7a20ec36688190d121dd43418d1702ee273c44f83350ad21b4c4e1821315a21ae40d840e79a9a1bb46a540c181ea1a3462940a989de02a40608b71038a2dfa06dc6e7050903064538c8316862dec5b888a7159a0614508896f1e5e2edc18c83151e561c6c1d8862d16de0e1415d85e1016a039c1278c66817f) (ReplayFast.packedGroup 6 0xa344538acd199a068c01a4009801a004408d801100022dec5b78637125e273c2d9898913e2003400b8b711056009c0d2898f090a00545b9800d04120f3c16f82351422002200acb750866268c0334009800221f40338acd001100460008226801f2dbc33d86750cf20344000800d01562dfc4a38128801312fc1148490800f001c00680090b1201ac5b9800f06c2096c23984750455003e0068b73033a001c104858916de01545b88b7b163a2dbc31b882b0002273c49781a5014600aa004cb6f103219ec5bd8d17000224bc4e7863700d600343f584e70692076458e823f16e6035403b82f1080215ac1c88b750012148c0b8400980020ba406f82c0800f000403f4005800a3602001c00316e500065bd8007001e00240008b72801f00245bd8cc900122dec0038b7f001a2dbc5ba8b73003e029430d4001800200345bf8b6f161200743d4893b16e2023c0344007801202cc5b9800716f600245bf8b7503f62dbc49d805f008a232404e8010800f2dec00680150aee00245bf8f991a4236fc01280230f1e38ec2fe80ef16ea2dcc0fd83a51eae012c7d48093012e0b7c2af819d1db63cb40358b6f139e24ec4b78033012a09041d888c916e20494069866f0292021415b80191a6e003c1c180071de63b1c01c899b1abe03dc2508ba71e6a0bec6468031003500565bd800d16ea2dcc0ce8b6f001200545bf400f9a6e36fc6908da9063a2dc40078b7280672dfc5098b6f0066017c01b840916e900de0068b6f0326029c04a81e080672dfc0068081023224ec1728b74804f2dbc4e7803a802b24ec0fd801480372fe47cc85a50111002600680090b1100564e780be801308245bd8b7305c600340ce8d21028a00cc0048df9015206cc0138f7716de19ec4b789cf0b4a3e64796806b1422229c56689630f52145c5b88dab00363ea479881c500a20ae41378153002a3d5c6a38d45087e391400080c7161a34dc4f5833517563b6c2db8455154a3b1c3ea8ea3154e2ab47558f171c1a027c12b8657159e0e2468a863d171a3dd4760816d174e2bac73888d100e500ce5b98b6f001a046c19880dd033a2dc406880cb018e01642db8edd16e225bc5b789cf14222ac41d38083075200cc5b88b6f00de04d40d24033887e0a840958b6f0c66273c01b8c1100f61c1c0e681770585009e5bd800d16ea2dcc2ae81fd04d2009c01987a9001a2dd42ae81fd04d2009c035822280672dbc49d800d00d608f2013c55d079e014c11983bb08e6151a012c025004700fc0e0400d801a011c059400d81e2009c5bd8b6f139e0034459806b16e20ae4011834716e602dc5a4402380462dca013c04d00d600345b98023068a0d2c0568b6f057202dc17181c516f6009c0788e3b03ee055c00d8032804701ac078801b004500365b9806b001a03c400d400d81e200345bd805b004f28445b788a70fa608ec682400d96e22dbc5bd8047199208245b98027017a2dec02d8b6f16e20ae40238cc916e602dc1048027018e0b8c0ab80231c7600cc226818500d600340238cc9015a140c0c1832512ae15641dd8115011a0572019cfa91e5a00cc0238b7b199215fc2ba8b71030a2cdc7ab8d21028a37e40d98dab02a62c342fe81d716de273c78b8a1100d6229c04a8d47176e1cb44dd8dbf1a6e33345568ec713ee1ee418e81f50b2a2f6c03e8d4d1eea3e6402b8105174e2ffc1b8805c80b72dc40238b7b199202ba011cb7116de2dec0238cc916e62b34453896f00463cac72281c480472dc40198b73166e2dec4538acd1a4205146fc81b31b56054c5868b6f139e011c6648f17142201ac71d8209038a0b8c0c282b901ce009c7ab8157016e032c06380bd0aea15fc04a80e307623a645db8f2d08a22d9c7638ccd1b7e07d418e8f7500fa0f1c5758c8d0cfe008c2ac805a80473ea401140578a1a015a02ecf2d1f32040a02dc183064a023407f80fd040e077a02bc1db1631011e5bd804716fe353c28f8b7316ea24ec5b789cf142203644b780eb16e201e40e883b0808f2dec0238b6f0cf62dd41008b73142201ac2834047808e01365b880f0808f2dd45b982df04022dec0e881570572061415980d116ea08045b789cf16e6284403588a7199e0ec45db80e316ce2d74228855d012e2262019c03316de100c019800916e500ee33c80ba80733b6c4cd84b0806f2dbc4e7836f0c21008e7cc80fa801f383c5ba8d21007e2dbc0328023001d00ce0198b7b00b62dbc415863714222c74558870f018a292c01b86750cf22b341024037956228445b78b7b139e30440d2836f00562b2c0e68aa1185e1cc406640359422011a019c03516fe035c5f48b7116e600cc068802680672dec58e803516fe035c2c58b6f0c6e00cc05c84d880672dec5b98b71006a2dfc06b8be9020e00cc085805d007100ce0838d3716e60b8c50885a51f3200d45bf80d70b163d5c5f48e3b1b7e34846d5831d007e05140d58b71166e03d42fe818516de2dec4e780370c6e3c5c76d80ef159a229c050872d176e1a9454080e301223cb47638aad13d627dc68a803302121b540368e0d072e026c68084f1167a2e9c06d8f3502060bec7d48c8d009a0c0c01d80f8807328445b9818516de273c31b806b114e2edc35280e3155a27ac4fb80330f7200e41a2805682170174226806b001a2dd412c8a8b04ee0e742ae809702d2)) (q (ReplayFast.packedGroup 5 0xc12002cb7500162dea001cb7b000a001c0018218800b000c346868b001e2dea000c001001a2dea001c005000500260028008801f00141d7400d800a049a005c0051991001e04580048007229c0728b7b02621ea45b88003000e00040e48c9112de10ec0088b72800f229c107800716e2000c0704007914e083c0058279000e2dca005c00d002e1faa004c00b16fd001e0038b7507d5001e003801f00c1001e5bf81f90fd6000e0078b7f05d6000c00a8193001e2dfc0b78b75165e1634061812f14361cfa001cb73002a0624001800716fe051c2c38b7b001222cc1a883650042108451c835d16f22dd400c89f900ea2dec004835116f2272c001800716fe161c51c8b3500422dd4203802906ca22cc00a8891059206240878b59123e16dc3f2814d01e6080a00cc35116f2272c5bf858714722cd4203802906ca10844598015037900260038b7f002a2d6400a8009029a094c0038b7f0006161c0048475005e155c106853d0a962dec76e8b35002a2de44e5801b0395002600a8b7b001210b41c288a7158a001c5bf80030b0e002400c85b7005e154400a84290862155c65b8ea30faa2dd414b82d7085a2de41c28b7b028e006c202823080372de400a81f080331c7400a4009802a001c5bf85870006283a003c1ff16ea00541f54003802a001c1648b67081a106c1da8b7f16f6286c6458b75007a00b47058689130630e40ca800302a2321414e854d0011005e43e801516fe04044a3804f0f2a1e5c270815506e6356a00ac001001e0b52001cb79008230e400182c909ce06240db893716c208040ca8b7e802322ac34689b904ba04fc09d868d115626dc22889b9070a050c5a583350086050c09d827f02f20d6a005c19d033e06140438b7080132dfc394872504160a22002c0050012229c2c48b73033a003c0008b6f041201541658b7a80130024002c0050016003445380b504120aec5b9812500e1002e5588b71001a02d415d842a800b2dec00788a7002a00440078b7305c6003445380b504120aec50880eb0f521f4c11d8acd12de2edc0cf87fd10022dc4682817705321b1409b81a108ae0a4c4db816507aa07940bd857f08a21a5c07483ad03d20fc41268237001604745c4895501320014254401596f2272c5578af70192030446d8d9107fa1cf450e86988023003c66788010441003e007800d16de2dec000820916e606745c980b0801f00245b981f9038a2dc40078b79113a2844076400f96e6162c06782e308ae065c5ac804880130d6c5b940078006001c0078b72800f000403f8b73000e00044f8800d16f624bc5b789cf002e01ac031863710fa16cc4c4800908ca) (ReplayFast.packedGroup 0 0x18002000c45380b516e6000400282df0012))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 9, ReplayFast.get4 done.1 0] = [0x40008a008008000000040000000000000000010009000000420000080000000, 0x40008a008008000000040000000000000000010009000000820000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a008008000000040000000000000000010009000000420000080000000, 0x40008a008008000000040000000000000000010009000000820000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 9
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008008000000040000000000000000010009000000420000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a008008000000040000000000000000010009000000420000080000000 (by simp)
  refine peel_all [31, 53, 58, 84, 87, 100, 174, 207, 219, 229, 231, 235, 250] 0x40008a008008000000040000000000000000010009000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a008008000000040000000000000000010009000000820000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a008008000000040000000000000000010009000000820000080000000 (by simp)
  refine peel_all [31, 53, 59, 84, 87, 100, 174, 207, 219, 229, 231, 235, 250] 0x40008a008008000000040000000000000000010009000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 (by simp only [e0, iff_true, iff_false])

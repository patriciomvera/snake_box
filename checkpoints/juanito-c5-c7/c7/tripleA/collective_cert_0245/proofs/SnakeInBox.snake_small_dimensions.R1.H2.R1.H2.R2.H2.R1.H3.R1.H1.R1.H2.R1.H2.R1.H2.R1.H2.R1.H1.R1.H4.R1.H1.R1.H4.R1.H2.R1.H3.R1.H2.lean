import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe55c3250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x1576a7290)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11462126a)) (leaf 0x1c23646b899)) (.fork (leaf 0x20220438841) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xfadee25c)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x2b5)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x1306594b0)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xf0dda3b2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x173ee02a0)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13a844)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a626c4b893) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x106605262)) (leaf 0x1da3346588d)) (.fork (leaf 0x1fa1f43683d) (leaf 0x2023e4708d9))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x141e7c284)) (leaf 0x1e23a468871)) (.fork (leaf 0x16a2a4528a3) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 15 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(start h 2 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 41 5 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xeb5cf252)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1656c3298)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b62f26e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15226444809) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xffdf825e)) (leaf 0x1aa33462885)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x136e6627e)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1be27c4b88f) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf5de4258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x184f022aa)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x10ce12266)) (leaf 0x1b634c49853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x14ce9228a)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1ce2a453827) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 44 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xe7dc838e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x15e6b5294)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11762726c)) (leaf 0x1f236464899)) (.fork (leaf 0x14e25c47887) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xfcdf225c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21d434839) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x133e6027c)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1422744681d) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf3de0258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x1538f6)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x13b8c6)) (leaf 0x1c23746c8a1)) (.fork (leaf 0x13a2644a815) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x109e0c264)) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3783f) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x144858)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b452885) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 15 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 60 [58, 52, 28] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xee5d5254)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x16c6d129c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0x11f637270)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x19a27446885) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1035ff260)) (leaf 0x19e3346584b)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b66f280)) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844e821) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf7de83ce)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x18bf102ae)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x12d653278)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c895) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10fe18268)) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f43c871) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1478de)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe6dc6250)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x15aeae55a)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x11562326a)) (leaf 0x1c236464899)) (.fork (leaf 0x3105208c11021441004) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0xfbdf025c)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x2bd)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x13165b4b4)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422744d895) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf1ddc3b6)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1528f4)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x125e44274)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x16a2744a893) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x108609264)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2023fc7c8f7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1438d6)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16a2a452885) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 18 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 25 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xecdd2254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x168eca29a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1388c0)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44688b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1015fb260)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1fa3ec3e87b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x140850)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1822844e899) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xf6de625a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x188f0a2ac)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x12c651278)) (leaf 0x1d639c71863)) (.fork (leaf 0x16e2644b817) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10de14426)) (leaf 0x1aa34c62895)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x14fe9828c)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1d22c4548a7) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 45 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe95cb252)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x161ebc296)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13783e)) (leaf 0x1be36c698cb)) (.fork (leaf 0x19226444885) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xfddf425e)) (leaf 0x19a32462885)) (.fork (leaf 0x1f21e434839) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x134e6227c)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xf4de2258)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1816fb2a8)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12964b276)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16a2744a885) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x10ae0e41a)) (leaf 0x1e238468851)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0x149e8c288)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 43 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xefdd8256)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10c169) (leaf 0x16fed829e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x121e3c272)) (leaf 0x1ba3546689d)) (.fork (leaf 0x340580a012223044010) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x104e02262)) (leaf 0x1d63346588b)) (.fork (leaf 0x1fa2043e83d) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x13ee764ea)) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1c230450891) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xf8dea3d2)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x158900)) (leaf 0x820e410819))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x13d84a)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x111e1c268)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043e871) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1546a128e)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 54 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 24 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 40 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe5dc4386)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x157ea8290)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x114e2226a)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x18a25442883) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xfb5ef25c)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1ee1fc3b867) (leaf 0x2b9)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x130e5a4b2)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17626c4981b) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xf15db3b4)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x176ee62a2)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x124e42274)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x107607262)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x2023fc708df))) (.fork (.fork (.fork (leaf 0x10c151) (leaf 0x142e7e284)) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a29451885) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 15 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 59 [63, 51, 123] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 56 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 5 (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12a8a4)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x14d86a)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11c63126e)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x15623c45883) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x130830)) (leaf 0x19a31442845)) (.fork (leaf 0x10c17b) (leaf 0x1021fc3886f))) (.fork (.fork (.fork (leaf 0x10c14b) (leaf 0x137e6827e)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1568fc)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13c848)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1ae2644b887) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10d613266)) (leaf 0x1b235469895)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14685c)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1131a7) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 5 (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1298a2)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x14b866)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x11862926c)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15222443885) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x12f82e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1f21e43a859) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x13466127c)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf45e1258)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x17e6f52a6)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x128e4a276)) (leaf 0x1c2364688a1)) (.fork (leaf 0x13225442815) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10a60d418)) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc3785f) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x148e8a288)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b452885) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x12b826)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x14f86e)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x139842)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x19a2b446885) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x131832)) (leaf 0x1b63346588b)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x1d232454889))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x13be704de)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1c230450899) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xf85e93d0)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x18c711620)) (leaf 0x720dc0c817))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x12de54278)) (leaf 0x1d239c718a7)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x110e1a268)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021f438861) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x153ea028e)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xe75c738c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14a864)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1368bc)) (leaf 0x1f23846c899)) (.fork (leaf 0x14e23c44887) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xfc5f125c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x63e)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13e8cc)) (leaf 0x1f23a454869)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x17aeee2a4)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x126e46274)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13a2644a885) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x108e0a412)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x145e84286)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16a2a452825) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 15 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(finish h)⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 57 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xed5d3254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x14e86c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11e635270)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1025fd260)) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a66d280)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xf75e73cc)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x15787e)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x12ce52278)) (leaf 0x1da394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x10e615428)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3e841) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x150e9a28c)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1d22c4548a5) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xea5cd252)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14c868)) (leaf 0x2023f4708c1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11a62d26e)) (leaf 0x1be36c6989b)) (.fork (leaf 0x15222442809) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0xfedf625e)) (leaf 0x19231442845)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13f84e)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf55e3258)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x15587a)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x129e4c276)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x10c611266)) (leaf 0x1b635469853)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x1458da)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 34 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xf05d93b0)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1508f0)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x122e3e272)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a626c4a893) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x105603404)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x1f23a46c8c9))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x142854)) (leaf 0x114a27)) (.fork (leaf 0x1c62cc528a3) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x12e8ac)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x18ff1862e)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x12fe5827a)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4981b) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x11361f26a)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021e438861) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0xc217c28821) (leaf 0x148860)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 24 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe5dc4250)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x1576a754c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x114621440)) (leaf 0x1f23646b899)) (.fork (leaf 0x10e21441803) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0xfadee3da)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x2b7)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x130e5a27a)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d81b) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf15db256)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x151872)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x13a8c4)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x14267d284)) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 47 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(prev h 21 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(start h 3 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 41 6 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12a824)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x165ec4298)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1922a444809) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1005f925e)) (leaf 0x1ca33462885)) (.fork (leaf 0x104a07) (leaf 0x1021f43886d))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x13766727e)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf5de43c6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x1857032aa)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12a64d498)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1ae27c4c897) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x10ce12422)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14d69328a)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 22 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [54, 56, 62, 64] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 44 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x129822)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xea19431845) (leaf 0x15eeb6294)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x117e2826c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x18e29c47887) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xfcdf23e2)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1f21e43a869) (leaf 0xe21a428849))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x133e604be)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13a2544681d) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0xf3de03be)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x17def42a6)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x128649276)) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a2644a885) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x10a60d264)) (leaf 0x1c234466851)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xc216424819) (leaf 0x1448d8)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(prev h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0xeedd63aa)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x16ced229c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11fe38270)) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2344280d) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x103e00260)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x16a2944a885))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13be70280)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e821) (leaf 0xd95ab354))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf85e925a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x18c7112ae)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x12d6534a4)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x110619268)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021f43c841) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x15369f28e)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22c454829) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe75c7250)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x15b6af55c)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x115623444)) (leaf 0x1c236464859)) (.fork (leaf 0x12e23c44887) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0xfbdf03de)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x2bf)) (leaf 0xe21b41882d))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13e84c)) (leaf 0x1f23a464869)) (.fork (leaf 0x1422744d88d) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xf25dd3b8)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x17a6ed2a4)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xf21041c819) (leaf 0x126645274)) (leaf 0x1c237c6785f)) (.fork (leaf 0x16a25449885) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xb215c24819) (leaf 0x145683286)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 57 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 12, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xecdd23a2)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1696cb29a)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x11de34270)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x101dfc260)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1408d0)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1c22844e899) (leaf 0xd85a9350))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf75e725a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x188f0a612)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12c6514a0)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1422644b895) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3e871) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15069928c)) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1622a452889) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 17 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 45 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe9dcc252)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1626bd296)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1378be)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1922a444885) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xfe5f525e)) (leaf 0x19a32462845)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xd216424845) (leaf 0x134e624c2)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf4de23c2)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x181efc2a8)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12964b494)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13a25442815) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1338b6)) (leaf 0x1ae35469853)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x1b216424819) (leaf 0x14585a)) (leaf 0x1141f7)) (.fork (leaf 0x15229c51827) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 52] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 44 0 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1706d929e)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x12263d272)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c4a893) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x105603262)) (leaf 0x1d63346584b)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x13f6774ec)) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf95eb3d4)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x18ff182b0)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x13d8ca)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d893) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x13583a)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021f430841) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1546a1540)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe65c5250)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x157ea854e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x114e22442)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x12a23444885) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0xfb5ef3dc)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x2bb)) (leaf 0xe21a418829))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13165b27a)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xf1ddc256)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1776e72a2)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x125643274)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16a2644a893) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x132834)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2023e4788e9))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x143856)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16a2b4548a5) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 47 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 21 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(start h 5 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 56 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xec5d1254)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14d8ea)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x138840)) (leaf 0x1c23746d89d)) (.fork (leaf 0x19a2744688b) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1308b0)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1021f43d875) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0x13866927e)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1c23045089f) (leaf 0xd7da834e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x1887092ac)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x13c8c8)) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x10de14266)) (leaf 0x1ba35469895)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xc21742681d) (leaf 0x1468dc)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d22a4538a5) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 17 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xe8dca252)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14b8e6)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x118e2a26c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x15226444885) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12f8ae)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1f21e43a839) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x1346614c0)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xf45e13c0)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x154878)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x128e4a492)) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10ae0e264)) (leaf 0x1c234464851)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xf21842c819) (leaf 0x14968b288)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ca2d452885) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 16 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 37 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x14f8ee)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12163b272)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1318b2)) (leaf 0x1b63346584b)) (.fork (leaf 0x1fa2043e85d) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x13e6754e8)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1822844c821) (leaf 0xd9dac356))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x158880)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x1821041e839) (leaf 0x12de544a6)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x11161b268)) (leaf 0x1be35c69897)) (.fork (leaf 0x1021f438841) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x153ea053e)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 40 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 96] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xe7dc8250)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14a8e4)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x116e2626c)) (leaf 0x1f23846c859)) (.fork (leaf 0x14e23c43883) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xfc5f13e0)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1f21e43b859) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13365f27c)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744a81d) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf35df258)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x153876)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13b846)) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10960b264)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xb215424819) (leaf 0x146685286)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ca2a452885) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 15 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xeddd4254)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x14e8ec)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11ee36270)) (leaf 0x1c23746a89d)) (.fork (leaf 0x15a27446885) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x102dfe260)) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13ae6e280)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c23045089d) (leaf 0xd8daa352))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf7de825a)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1578fe)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x12ce524a2)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b22644b895) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1348b8)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc38841) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x14785e)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 35 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xeadce252)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14c8e8)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11ae2e26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1922a44c889) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xff5f725e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13f8ce)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xf55e33c4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x1558fa)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x129e4c496)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1aa2d44a885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x10c611420)) (leaf 0x1b635c69853)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14c69128a)) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16e2a453827) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 19 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 26 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xf0dda256)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1736df2a0)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12363f272)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a62cc4a893) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x105e04262)) (leaf 0x1ba3346588d)) (.fork (leaf 0x1fa1f43685d) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xe214424811) (leaf 0x1428d4)) (leaf 0x1e23b474871)) (.fork (leaf 0x1c62cc538a3) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfa5ed25c)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x2b3)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x13065927a)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x113e2026a)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021e438841) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x1021842f821) (leaf 0x156ea6290)) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 21 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f161ed83e116e52efe096811a951f095c12d8b7096ff26745bf899e96fb22545be8896975f2eac3e68baf151d2eae5d38bab177d2ebe5d58baf0f312e9e5e18ba70eed2eae5d38bab0ef52f0e3b7877117832f04316835106b618ac0358628978301b4034862906aa18aa5dfc7950f5a1ebc57b878e974f2e9c5d08766974f2e9c54a8756974f2e8c5d3874697472ef45d18734977b1cb43978bb780a218b4199804d0c512ec65da8bb110412ed64098b8310292ec65d88baf1756203c3fe87ff17762ed43d887970f321e143c387790ede1dc403e836b0c552ed65d68bb117462e9c54a8bab1742203c5dd88110ff22ee43f287cb176a1cd43a38bb70eae1d9c3bd4bbb8ffe1ff43cf867b0f412ee63ff87fd0fa61a043ea4bb797462e9c54a8ba10ffe1ff43e587cd0f721eec3d68795176a1cd43a387570ece1ddc3b78771013e0e243164bb58f761ee43ff87fd0e5a1cbc050838b0c592ec65d68bb10ff52eb63f68b7b0fdd2ec65d88bab175e1fa43f587d30faa2eb43bc8799151e1f2c5d9c7b90cfa1eea547ca8f0f612eb63ea87d30ede19cc3b84baf97562ebc3bf4bab97562e843b44bab97562a543ac4bab974e2eac3a44bb197462ec25d3cba3174e1cda5d1cba3174a1c8a5d1cba316ea2e7c386870f0e0a1c1c37b86e30dba195c36f4bb197622e9c5d58baf17422a543e88a8f0f621f3c3dd87b90e6e1d243ac87690efe1e643bc877b0ede1dc43b387570e8e1cd4396872f014a0e343164a8f975e2e8c5d28ba717562a545d08af7151e2ea43be870d0f2e1c8c3d987370f261d243bc87590ed12ebe5d78ba10ed52ebe5d78a950eb52ebe5d58baf0e952eae5d38bab0e752e9e5d38ba50e492e9e5d18ba70e252e8e5ba8ba30df12dd63788b750de52ea63d08ba90f3d2ec65d88ba1152a2ebc5d58ba5174e1ed43db879f0f422bdc3cb8a8f0efa1dac3ad874b0e761c943888ba98e0a197c3834a8f8f421e7c3b786710ee12bde3d0879f0f0a19dc3c34bb197622eac5d78ba1152a2e945d1879b0f3a1e143c38af70e4a1cec3a5875b0ed61df43bf876f0ee21da43ac87490e6e1c8c54786f90e1a1c14383807f06da18aa547c6f1151e1bca57bcba717461c4438987070df22bdc3794bb197622e8454a8baf17562e945d38ba3173e1e043c1876f0ed61d6c3a587390e761cb439287110e261c1437d80130dba1b8a5d5cba517561c9a5d2c71b16ee1c725d8cba117621db25d0c75f17021d825d8ca9517621d7254ac74f16f21d425d8cbaf17621d325d7cbaf17561cf439f872d0e4e1c6c54a871c97632ec45d7874097632ec45d0872a97632ec45d2871897632ec45d4870297632ec45d686ee97632a2c54486da975f2e845d5872897432e945d08716974b2ea45d2870097532eb45d486ec975b2a2454386d897572e845d3871497432e945d086fe974b2ea45d286ea97532a1c54286d6974f2e845d186fc97432e945d086e8974b2a1454186d497472e845cf86e697432a0c54086d2973f2a0453f86d097372e6c5234b9d948a2e6e31f8a4297232e4449f4b99972224f25cbcb9112752e565c88938972724dc5c8c63712692e3e00486a100152e36004869f00152e2e004869d00152e26002869b000d2e1e0028699000d2e160028697000d2e0e004868300152e06002866d000d2dfe000866b00052df6000866900052dee000866700052de6000866500052dde000866100052dd6000865d00052dce32086390c9d2dc631f86370c992dbe31c86410c952db631b863f0c912dae2ca800a96d3164c0054b678b22002a5b2c58f00152d8e2be800a96c315ec0054b5f8af2002a5aec57700152d6e2ba800a96b315cc0054b578ade002a5aac56d00152d4e2b5800a96a3002c2b48008969f002c2b38008969b147c0034b4b8a3a001a5a4c51b000d2d1e28c8006968b145c0034b438a2a001a5a0c513000d2cfe27e8006967b13ec0034b3b89f2001a59cc4f7000d2cde27a8006966b13cc0034b3389e2001a598c4ef000d2cbe2768006965b13a40034b2b89ce001a594c4e5000d2c9e2718006964b001c27080049647001c26f80049643001c26e8004963f001c26d8004963b105c0014b1b882a000a58cc41300052c5e1df800a962b0ef40054b138776002a588c3a300052c3e1d08002961b0d140034b0b8686001a584c341000d2c1e19f8006960b0cf40034b038676001a580c32500052bfe189800295fb0c440014afb861e000a57cc30d00052bde185800295eb09140044af384860022578c24100112bbe11f800895db08f40044aeb84760022574c22300112b9e110800895cb087c0044ae3843a0022570c21b00112b7e10b800895bb08540044adb8426002256cc21100112b5e107800895ab0024106800a95a70024105800a95a30024104800a959f0024103800a959b07840024acb83be0012564c1dd00092b1e0e38004958b06cc0004ac383620002560c12900012afe0748008957b039c0044abb81ca002255cc0e300112ade0708008956b037c0044ab381ba0022558c0c100012abe05f8000955b018c0024aab80c20012554c05f00092a9e02e8004954b016c0004aa380b20002550c05700012a7e000805500052a76000805300052a6e0208000953300fc0004a97807a000254ac03b00012a4e01c80009523007c0004a8f803a) (ReplayFast.packedGroup 6 0x2e3c5134d8f8c66297c61d8a5c9b1b293c6248a509b17328c61a4b0196022bec3234d899282126c4a14d878b9a179a6c2c3c71885360e22686309b03060c31a4d7f80ce18a26b3c63308d6359a6bdcd531af535f607680f5194535ee1268d409af310fc3174d7794de29ca6b3c429193d336e66d862e9a0b190c6828d670c6a11f40c14d75887610f45e086b318c535ce12681229acf359c3214d718f0a0da43c34ae184e62b841374d6f906a0f7c41b4d419a82048a6b6c2350b1618ea6b5c63d098e1aec2624d678b9a359a6b4cba51779359e30386429acb250425289429ac7253c4a88193032e19126aacd551aa135860f4824d0589357e1b0836716dd357608e868b0249356e2e585e69ab304cc21386349a1f05440aa8d0f0c69355e09a824d023d355631e86b10995354e20486329aa3131c31e4d4f8c06190a6a6c3750c55352e1d4862c9a930c6c1fa4d4784e609bc5768ae116e1351626a85589a8718f40d6865b035d350632c811e9a7f16342c3827699b30f2466c4d3d808e03b408d4d3b863e16241fa4c43845a310c31d4d398a1a31242f34d37895e12e43234d3588e218ca5a0c63d16822d1c2654d338a46150c2ae4d3182be059431a84750c6134be02780b29a5b157459785589a5711bc2464d298c5a02d433780b69a4f18b402480b49a4b133c26c8d23835218f25e7cbcf0c5d34860808b709a3f0e7c3164d1d8c560c7c28883729a37161c62485e89a3306ac31e4d178c8611bc2fa86069a27344c32a8bd49a2b312414185e89a2718a45538aab002d344605d862c9a1f0ebc3164d0d885218ca5dfc0ef177d342e077811a9a1318f40c781a89a0f07c40f481ed0ab2133c31e4d058c8618342e684730c0d340e0238cce9a0306140d44cff8c5a0e74357839a99fb16142f04cfb816618b267cc251023533de217844099eb18c42148479089d33ce0cf863a99e318b41ce86b7073d33be2dc85bb16e533b6129815119a9313e1ec8c4e99d7135426b826e99d318d431284210915339e2ac86c50ac133962db85b516e5338e36385890b1a18ec1288131060233860db826e99bf04c412682f704dd33760af8c9f085218ca66dc0ef01e618a466cc359086d335e6518276985b18c4616844e99ab078c6544cd38c2a1782668c359079210fa667c15102623336126811a9997076c31d4c9384e6324c09c83f4978f182c5e34cc98c76126418d8589099a129a663c62d0a660ebc1cb4cbd997a272a5c6cb8d1431331665e89cc998732f44e74cc1971a286a65fc62d0a4e0dfc1cd4cbd938e2e1c4e44b8d942a2e3450b4c6d880631b265dc1570c62055c0af86330852113265cc62f0c62177421e83e7089d32de318846b08520dfc64e8b331662113263dcc7b13bd32d663d89e0996731ec4f14cb183fa0b641394caf93de07cc4f84cad946a098451b4cab84de09cc56b8ca299530a741624ca7970e2db2652cb8b0431328e12c825516e13286237848e993f11943194c9d86920d745b74c9b8a7a07bc31e4c99970a09f40e44c778c860b7c63b825916e1325e12582c4992b18d41d4848a992709e43438272992318d41d786230915323e1d786230a663236266855899170e141c38b6e9913068431d4c87839e072c5b64c8588d6123a641cc250bc22d642c08b729903185c2f04c7f87be03f43184c7d8a4a14b45b74c7b93b62e244ee4c79876a122a619c407186531de16f8aed05c531d65b28b7298e7151c5b74c718a5214e45b74c6f8c0a190a636c40116e531ae214863298d318bc633c429087931965e08353069e318e0598c61808e18a262fc5e50d92178262ec42908792ba65748b7098b7009c18e862895d72bac577827698b303541d6862c98af2ce462acb0316dd314e59c8b6e98a315045b74c2d985a313e1ee8b72989b15fc2c18b7298970934097826e9893175c2e786310512190a623c1f103da1564622c4cd0c79310e1178231063e0fd2620c3370c7930fe1e983c316e530f607b811a98770a7c2fc86429873013c31e4c378c560d841a38378986b0b943214c338812041c5b98b8d16e130c61a98372985f0b8c3214c2d8c620f64215844e985718bc1e48353086d2f6e31a8bdb091530a606980d7184f122c31a4c258bce1b1c2f24c23829218d2610ca7d1519307e53d8a8c96ff2dfc4d34c1d96fe269260dcb7f134530665bf89a096fb2df44514c1796fa228260acb7d113d304e5be889c98232df444d4c0f96fa22625d8cbb110652ed65da881e981b2ed440e4c0b976a206a604cbb51031301e5da8816975b2eb43fc4c05975a1fda601cbad0fe930065d687f297ff2eb43f84baf975e1f9a5fecbaf0fc92eae5d587c897f72eac3e34ba7974e1e425fccba70f1d2f0e5e1877497ef2f0c3b94ba197421d925facba10ec52a5654a875497e72a543a94ba397461d125decbbd0e652fc65de8730974b2e943904bef974a1c7a5bacb750ded2fb65ba86f4973f2e7c3724beb973e1b8a5f4ca7f0d9d2f9e32085d897cb18fc1504be38c6e068a595cb2b0a462dba5f0c5590ab62cac3618b6e97bf180412c828505c92f7631480150ca2005a5edc3b7019e18aa5ecc48f0c692f5e18b832117ab006c3144bd3845a2f325e8c62f179f0f1c21b4bcd837a0934098826e979718bc0ab86310c6610a421d4bc98b0617a25e3c5cd0bc5)) (q (ReplayFast.packedGroup 6 0x2df26cbc89316f9305e4478c169b9b223460b4c15911630526e5c8891829304e4438c12982322146094b8d971a30426cec88118212fce5f98d9c971b220c5f9cbf310d133064368bf397e6213a6c9c85317e72fcc41c4dc7907a2fce5f9882698132fcc4154c0d90123032605c807181536466c88c08980f200c6044bf397e6301a6c8cbf3100930163f18c049b8b1f846024c038fbe300a600c7dd1805379e6f38c0097ff1f646004bf397e62ffa6f3c7db17e72fcc3de4ba997e61f025d3cba717512fe65fc8ba897e72fcc3d14dbd8f4e2fce5f987889ad32fcc3c64b7596ea35a260fca77183d363653c8c1e97db1b2c5f64dbb8d9a2fb25cdcb9b1b752e765ce8d8c97372e6c6de4b9d973a379a6e4cdc91b8936566ca8d909b9337246e34d959b2a364a6e4cdc9198136566ca8b8c9b93282c6e44d95941236526e7cdcf1b9537466e88dcc9b3336646cb4dcf9b9e32ca6e8cdd1196936666cc8c7a9b9f373c4ec4dd19ba2275a6cccd9913a9373e6e78cc29ba337446624d999b3232f26e7c9bb1b9d37464dc8dd09b3326dc6cc4dd79bae37026eccdd91ba5376e6ed8dd49bd737ac6f44ded9bda366a5becb7d1b85305e60b8de2982b30546f24c13982637ca608cc111be936766ce887f181d301e4008c0697ff1f5c5ff4ba397462f0a5f9cbf317ed2e8e5d18ba097e72fcc5fa4ba397462a525f9cbf30e862fc43848bee97db2fb45f486e09ca30754285863a984329d46108a7114de29b460f8a790d5629da6bacd750c5d2e0e5c1862c996307fc6584c4783d2311a6d5c3c71b5536d62d48db49c9f34ac31a4cd999b218ba63ccc790c692f7e6988bde98bb31743174b019ada08da5e6c2fb17992f4e1798bd296372c6c5804e4d97020192725c13d0c61392616f86429c8f11a43194e45891a18d2721c4910c69390622f86329c7f11843194e3d88c618ca71dc39d0c5938e600b86289c6f119c3194e35887218ba719c4510c6138c622786309c5f112c3184e2d887a18ba715c43b0c5d38a61cc862c9c4f132431e4e2597121482711cb8f0b2d3886255863a9c3f2dec0614e1d85c2190a70dc2e70c8538665c5857097cf31245f34e17873618b270ac3970c59384e18486289c2302343154e0f86e618aa706c4370c5d382e05c862c9c1302d43164e0786f218aa702c0190c51380e00a862896f32de419c4e01895218ea6ffc4a70c7530ce0848c329bfb18d43118dfa9a5318b40f68d289bf718d41d7848c9bf3130c31e4cf589aa171a61dcc3b0c652c9e037807316d92e165c284ea9a3f0e5c68f8b27168a33d25e8c62f069e2f426fbc4030b4210425bacb750e1536766ce88a89beb36744554df39b3a22b26f8c8ef11e137be47788f29bdb24344874deb921a24426cdcd9b123937a66cd891e9b3336644e04d979b2e27a26cacd951421364e6c98a209b2336445144de79492292a6c6cd8d14a5363e6c78a609bcb36744574de39b3a22c26f0c8ef11e9377e47788f69bbb23bc47c4ddb921a244a6ecc90d1229375e48689169bab366c4904dd39b36248a6e8cd991385373e6cc89c49b9b365c4f54dcb9b2e27b26e4cd951425371e6c98a229b8b36445154dc39b3a22ca6e0cd9b124936fe6c78a62976b2ed44184dbd949229326ddcd8d14a92ec65d8884a9b7318bc583843706be2dba6dbc50d0bcd30e62d585a7187204726dac5ab0b4e30e408d4db387920f1c3148047187936c61e48628965f190c5978b310c0936be1eb83c516e536b606585090c5536ae1e683c918c2333a6d4c587084a0fd26d1c50d0c5e368c31682b5056618ac0658d75028218c42148632960f18bc21e8b07086d341666c862e9b47368c0de8693036e0704682863c99eb2c345b74d058a1a18ac27f86150a6a0aa415886a9056a18bc2fe8cd90b66169c09885ad0b3a18a413b8679028218c46278d0502362edc0238b83075e060c16886330c86173467a4b838aba2bc657883969a0b03d40768a8f19463412578c39b169632726d3c5870b1a09ba6d1c2b10d520acc15a862f19b218a4286862b1b461634113822b045a141429a861509fe17a42fe8da70b6616bc2cf8d4315e22dc45c18b730ba605043184da7826235045798b71020e18cc5f58461085236960a086309b47076c01285350c2a141c2fe8cf3030a337c2d3863c9b430f241e383cd0c52011c08e4cd18c5e10fc66883c7187a18a26cfc50118f92ff65838c9e9a4b133c31e80491a492ebe214843e9a4b133c69281850c792fae1bd837f16dd2e7e0ac847d0c612eee06a83b30c592eb621f862e974b18ac1bb83751782316435c8cfa977b134c2678cde9773025c5b64ba997521ea25d8cbb1176b2ed45dc8ba717862e8454a8ba3177a2e945ba870b0e0e1c145d683210c552eb65dc8ba717862e8454a8ba3177a2e945ba870b0e0a2eb440587fd17f202043c24bb997722eac5d6880b17761ea25dccbad101a30144058bb90fc12ea65d48af717f21eaa5d4cba916ea1c2c5d28bbd17462a545d08bc315ee1e2a5bacb75173e2fa436686cb17d61b7432986de975b2eb45d78bfb0f761ee45fe87d30cfa1f526cec8a51ab2229a6cdc6331b36190c48d847b1231366e48d8d31123136664de8b85137d365e6cb862d13ca07c44f34d9793ce326c4f24d95941a2e2c5074d93943e35b450e4d91944a) (ReplayFast.packedGroup 6 0x18a47a0c1851c053cfe5e283fa9e7b0ed42ac4f3b85860ed46834e6d85860ed47364f39876a364277ccae11df209ca79bc22d1e6b06f41374f3384e61a4c13b4d919b2209ba798c7bb070a1ee271bc63318da38da797c5e90d7a179a5cfcd31173d2d4e5a985e09e5b0c6c6ff4e579cae0262795c1e503d62c9a794cd6d1e5134be0f68d2e9e53369c7498d919b221562793c4311c553bf677e83fa9e4b38545828e169e472b8413982291df13c861e78f1f8946386278ec1b704a209ba670c22d19c13c6e62885629e332544348894e9e2f25040c889429e2b0f046bc4f138f760e043dc4f11917e233a787c9ef13e207e40fa8b6c9e1b1e1403a87869e1725ec34a89789e1331442ae4f07928212744a14f05906e2f1441a4f039c3e3b42780cc511a9d3bfe4a88195129d3bf635a83fc9df737ac4d78b951baa251c4c0895512d13be65778b709def14dc29885351deb34bc31e4ef387960f045b94ed1805a3b426d8cc5b004a36c41fa4aa98c6218bc6168ec1155137e631e84cd1bf13bc61e886289ddf2e1c5b74eed8ba617a2775c23319c13ba64f7854d13e13b9e03b8b6c9dcb31446374ee38b1218ea5cfcb9f0c853b8624e8dfe9dbf17445b94edd9dba2dba584cb4b161137e624c8df89dbb31442e58c6e9db713342838558965f190c2e58b2f0bcd3b665488adb19113b5e2838d449dab019c6d88e0c9da70e0c1be8b6e9da300843224ec59d8a18d2631c34b18c53b3e1fd86ad07ed3b362cc85a3189d3b2e128863c9d9325040c389429d8f19e46c04ec582620bbc6c04ec3830a012c7014e798b1239e2760c62f08560f047164ebf96962dba75ecd6d1b22369a632cc651d770d3c3164eb98812101c5b94eb7879a18ba75ac317063e18a4758863a9d6714346834eb18c7a06dc7484b858a5612845c24eaf98a23a2a736c1e903e207b431e850d188e341c2ac863b09a639b2756cbb7015631843168c9b1c293aae3218d311c913aa659c8be09d4f36446f34cf38c7606dc6794ea585560a9c13b4ea38302309a750c62d17d633c274fc4cf1bcd31861a7835318c218b274ec2f5037a2b82746c97b12f23a3425886469d3720dc07c883498a315146284e998c6202247258e979c0e348603d807916d931fe63f8d209d2b03ec3224e938b1239e46d34e918c7a012c6804e8f8b0617825bcc32d09a22de2746c97b097a25e2745c55f0d7e156a680cd010c79314e5598d2096272c545898e3696132c246294e63976e398a744c63b063212646ff4e878afe0fec5b085e49d0b39ac5ec4e83844a08a45b84e818b362dca73fca3719de28d25acc5e116b2179a73ec5b30bf939ee5e08e0c9cf306f431d4ca58316329273bc2cb05a2392a653cca716dd2aa62e98b72955b2ab45548e4a9ceb25ec25b897897df257c4ad8a9517dd39ce2598b6e9ce317242f44e6f837a39b6119826e97df25c44b6898312fe37a46ea89b1135e2fbc6f98a011bc539ae23586329cd334dc7114e6785363996321846f0c65398e207811a974711b43194de78ab62cdc5f04d9199d6371e0e0863a9b270cac3234cc1928a254a5c9c94512ad37b66f68b929bdf232c6f74c7b919631ea6cecd9d11752e36428886a996721444384cb5905220ea603c82910812ffe5ff8c0697e72fcc65a8cb3171a33046048d929aeb35d43164c099812371a5c1cd2d170530266048d911752379a5bacb7517452fa65ba8be8974f2dd45d34e5396ea394a5f9cb7517e532d65ba8cb499672dd46594b8d96ea2e32660cb751981364e5ba8d929b8f2dd46e34c0996ea30226c8cb751b21379e5ba8de69ad32dd46b44dbd96ea36f25d4cb75175139565ba8e5497f32dd45fc4e618b7a0f9272fc16b054939760b581a49cb705ac0e24e5982d608e272bc2a301352eae151810c974f2e9c5d54e53974e1f0a72acba71ca92fe65fc8e5297d32fe45f44d699ad21efa6decdbd0f7d2e8e5d187be9cab35a43e24e539b7a1f125f4cba30f892ea65d18ba89b7f36fc5354df59b7e29a25cdca3b173537266e48a329bc7378c5194dcf9b9e37d26e1cdc31be92fbe6e789f897e3370c4fc4b7f93122dfa6cdc9891b352a564c38d9a97eb258c4ba4ba192c225d26ebc96312ed2e465c8894c9bbb37746eb4dd39bba374a662ccc51ba52fde46288d69b8b231446c4b7d90f62df26cbc87b1b2d2ec65d88862980b2ec44304bfb97f630125d5cbab1b8935a66b487a497472e8c3d24dbd974636f25e1ca6d14e52fb636e8bec981f1b7c5f64dbb8dba36ea6f2c6df1b7536566ca8a309ba337446f24df59ba227ea6f9cdd113e936666cc89f29bcb36644fb4ba397461e2a5d3cba3174d35a65d18d689b7f296c6df4d8f94b2363a5cdca4117352e7651f8b9c9b93281c6e44de3940a37226e7c9b51b9d370e4d98dce96ff266c5bf4d9b93322dfa60ec997183937a64ca8c1c9837264c60d4dd59322306a60cc98f18312e464998b90973324c45cc4b97925e2e5a5cac92d17292e4e4958b929baf242c6eb4dd39212375a6ecc9071bb137064828dd89bb7240c6ed4cbd9202376a6f5c8ff1bd537b647e8dec9bbb23b46ee4cc591d637726efc8e91bbd330e4738dde9bc323946f04def91c637ba6f8c8e11bdd2fce5f98df098f723746f84bf391be2fcc4644cb5919a2fce5f988b899672fcc45e4b7d9122))) (q (q (ReplayFast.packedGroup 6 0x10a41ae8629155232e471685e5078e17546bd8b2c958f2fec31186350c16190c5dd81570c6218cc5cf8ac90c5a09340a881310d8218bc2148cbf0c520a5c5e58cb91c5a0d742f283c7079617546a08c33165b2fac7234cbf86b20f242204bfb976e188c31a860b0c862eec564862d0c2a09340a882ef02621b0430f82c3058e3d3464d82d11e6609cc31d820309ae2fec31781570c6218cc3168cdd071232fc2b04bfb8c4618d43058bcb0c852eee564862d0c2a0934311863502a2182c32182ef026236045dd8bfb0586326c5968bb71c2a2b2431686230c6a04c40a8860b0c860bbc6c086790c560d3c3174b2d959218b4311863502620544305864305de360433c862b165a0d3c3174b2d8d822b2431686230c6a04c430a81510c16190c1778d81177619e4584862917f60934163829d058618ac30f8e0f1a3a18ec79982cb1afa049c6528b2d194633443178ac7157a2ae46358e98961318ac1a68b0897f7188c31a81510c16190c17781311b0219e43158ac90c5a09345fd8ead02363adc317834f1c193ab630586430c4618d40a882ef0262360433c862b17762b2431686c11d5a383c1a7862e9d5b2edc30586431d5a0ab4311863502a20bbc0988d810cf218ac5dd8ac90c5a093475a853316792fee30586430c4618d40a882ef0262360433c862b15922f443164b2d965a18a2756c6230c6a18540a8860b0c860bbc09882971b0219e45dd8ac90c5a093436082c51d5a2fea584c3171c1d3ab6315862f17a230c43148ead1afa046a5fdcd3f17f532fe3168e15197e385c1ae8c9d16122eca561cbb7066e046a59ec62f069e38526afcd5f16de2ece2ea8cba97f72fec61a4ac98c5e188c31a8ac91b5604fc3188c5d0c652b265648bb31d6e2cf25c4c97b097625e259ec6330c5e10a47164bb395923adc31186350c16190c30a81511766093417781310d82187c31881571b02050431780d3177618ac6188629008e03d40768ca304ee3ccc1398d3f0c76135c18f8d1d1c0235346ff83f917820d3c1ab8347167a2dbc5c48ae31586150c2b081f116562d0c5a282c51c1218f414d82cd0322314c5568d1915362f8c04c8e5d01392b8e3218e491c3a2b8c14d8b7095932b2431486230c6a18bc6d586c117ba18ac6188c591a6d2f7631186350c5e36ac5ee4ac98c661b0431786230c6a18546d58131049a0544023811b15922f7469b8bbb1862034c305864305de2ecc744825504be09740938b630c561a241308e5b1c5a2c1c73d8357085e2cb46a68a97189a3af4671863d16722bf41fe4b398c7a16842058419083e2ce40f88b2b058a0d941b18c3b1cd12ce62b08d5116722d1c5b74afd8b420fa457e841116f20ca45e2856116122ce45878b6f163a17ec71e4bc583e212fc1628c3b1c452c3e59c8b0f16de14fc3234a9787ea0fe420c8a969a6f188c31a81510c16190c762863302ae34da5eec6230c6a18cc0a08d3798ba18c25b1c63b0b12011c311863502a21b04315831f1a7638b46158e7b07f2102c20c840d083e2c5c54b8d4d174a155c1d2855303da37fc7008d510c7a125c57f8b631a6e2dca54bcb170c4618d40a8860b0c861b042228afd0c62055c6c0829701a217945b08b3f17ce176c73083e318fe03fc56d8645152e38e2564c615049a188c31a81510262011c093811b0c5e36ac744860b0c860bbc36082c31e8a0b1c16886331b022eec06580a90c5630c472d8e2d160e31741ab84330c62050c564831f17b92b26318862b0c7a07ac0f88ac9049a35346908e771572328c5c58ca50c7616246228d3b0bca0fe4700840b081a2cec5e28e731ad532961158ca4986318ac18b8c3097bb18ec596c02b17ae33b67018abf0316328a744c6230c6a3a243158633028218bc3188dab18b93a267448c2b0c513a2631186350262182c32182ef0c3e18541268f330d8218ec13984d71a7e0c7c7008dff04ee054474481bb1e8a0a4c2f28b3b19da2f0472d4ced8c76188c31a81310c2a09340a880470236182c32181ed0c660bbc0c88ced024e0c7c5d9862f17a2396c6158cfb1a4e2cb41a38e391c062f740658a9915562dbc01983871cae00d272dc62f1b563832744c6230c6a04c41268151008e046c09386890c16190c177861f1e661b0431d827309ae34fc18f8e011bfe09dc31e8e89092a126c72d8ec50c660a64346815b0c622a945e0862f085236ac5d64aa58c760c7c71c8e0317ba2afc54b8aa5011600cc01b80351cb22eac0858acf15a62c0272dc63d01a603445dd80cb1c1e35345e08b03167a38e47018bdd16de2cac55f8a970066158401b80350a86396c5d581c3153e05bc70e8af302152fee62485e49767031c0ae8ec4976303ac0788b709d632ad45b84c4583da311275dc1531d7618ba765cecb1d6130165da8c05109a2ec441a8685106d2e9e7838ba70faa1f4c5d98bfa9e17262c785898c9eaf274428789d29eab28bc1278a2c976b2ed47a9c8231d6e2092783c7071e0e18ec19187049e0f1c1c783862b00621c12783c70706421c125d8c84717612fee7298bfa9d933b24783863a9ea30c7c7074db78b9a36da7a7c7851a421e1a7a6cc3b058d3d2e31e81ed1a0306dc680863c9e9325040c689429a0301246804f47837a07042ac4a9399f62a4c7054f4583da0b0a72ac2950bc1362e6c5864297f32fe457b8e549e87) (ReplayFast.packedGroup 6 0x2b5414d8d8a9acf18cc23584291ace2dae5b58e4695c709dc55c8ae29abb35743148abf1c732f5432a8e389d270bd47494f69836a19127b3cb4d1c8d3bb62bf8eec9ae7356420e8d729ecb09347994f638bd211241fd4ea396f235647514e9785ea3582593cb271d2d3d8662e86329ebf032c5ed4f5d833a066c7014abd82e6356455e8bd89eb72de40ba8e449eb3167429885fc953f18bc1e48e0c9c6718ac2868e329603393c3194ad3883a2f626e3c4d71b8d33e60278cf8975707440eb863b063e18aa6c9c3271b2539660988cf89937326c0f8862c9caf2edc72b4f078ab23c1c6c84aa58c3a309a72bcc9b0162385262cc9671e3225927a2c24b1e892de65bc8c590c5535ae688862d16da025464f4c2d8ba630b2732c29d1cc939ce1c88cfa9dc70094771802318b60fd2587c62d193632e25e2c62b0a060d9c7034aa9955215625dacbb510bd2ece5da885c974f2e9c5d94b79819e18b41d880db0c6931661db8c590c692eee1768bba9a3f347c3164e5b9cb618b265fccbf0c592cb6596862e9b6300bc6d84d2f82aa34ba5c2c505170930e62d48c389cd304fc31a4e639d6e398a5ddc131049a2eea70cc49f1c312bf65fd85e095c72b945b84b4387562d0a740c5a51d01343e1168bbc9d133a24317835d1d6e3832744ceb71d12343c5714cc192d225ac66089669df735f413b4c5588de31525a1c14b0c55302e7298c0118162d0c31888db1e1a37845ba8cbd17fe2e5c6038b3f129221bc4ac8c1112da22fc4c288cf1bd237c477d8de296732cc42f44ce38c6a18347274ae395c60544311863495c72b8c31e853319c618ec26685070ac9338e0a88ce30c6a39946fe4f3785fa3cda54bca970c69338e299862f0222045c0aa8ce31cb618a41758d7d1e652b8e6398c510c8618f4299862f0222045c175815102aa338c72d862901ea03b46be827715c634c46fe4c738a8631ca671c1510c6a189454bc425184d396e1ac83311c292d8e07786289d1318bc1a48d79086218ca6c4cf171b1218f269bcbeb1d42385c2948c9c97bb162431d8e79036e070431e8e5d875e14cc2ac4be38c5a0eac70a4aad8c6a0ed4629c63508d639125a2cd99140530362c485e09d2b18d41da8c269c670ed47074d098c560c7c6844c558c8634c46174bfd97fa09ba718ce3118aa38ca5fec6a504e93bc63178bc100ce3bc47064e0198920a3c2f34cc192ca3c646604e219c421aec7004b05960a2ff25dcc0951771306e60e8de3135e375460d8f0b12f92b160c58b70992717c461f4caf962e2dca59fc85510ae213474d8cb49c6338c459f8e329b9f2a544c18de9136225fc6ea89af1b9e25f460c89ad1ba237245008a0313fa32bc6cc4d21973a27fc6cacd9514712a6e3148c0f002237925dfc78500e21e1a770cc0b168537fe6ff8ee1032218a273dc867080a21926f1c9b11b9e37cc6f14cd599aa18c26a6c1411d8218c2764c4ff0a0a2dba78bcf171d9218a26f1ca011bc530fe3178c3f16e52c0e7078b031a992b6e29a83af0ab1348e45a88b7086618ca611c42b1c5930fe61f8d43885e38b2783c4cd1e0d2e960a78db297e728f46568b9a96fb12cc7124c458c560c7c3178509099a18f41258dab05ee31140a98b7d17e638341a9862900922e946a18137184633ac6b68cd29a87133431e824b0c5e36ac28482f7063e38b46a184450c6204c46758d6d0286334a6a1c3fd07f204e46b68cea9a1318ac1a783ab1c1d3356634863296fb0bdc62281530c5618bc26b831f185618a45be8c6b0b12144462f85e50c863124266863d0092092c66a8ba5058634246a18d2315b618cc73d8bbf1b56135c0988d3b1a8234f42e28ef89cf718bc61586290092054c1e38bd118ba38b473d8cbf1c1218c421980c701a2187c54d8d2102ae324c7258ac504be3a546514b7d96fa31140a982c3099a092c31e4b7d89ae13541488cde97e718ac1da81770c5e05f43158d1d069e3194622862c9e0f092c31e4c6b8b1214442f04f2399f2047c55a8f229d5331c470b4b0396063aa42ad4ae995722ba2792ce171e4a31aa755cca31d552fbe0128e109eaf35b414985e09eab3d547ab8bee9ba33d5c6e84f539ea63c1c5f94c099ea63c1c6044c05980a2df26cbcc051b2d2dd67838b7497d33c1c5f44d699e0e35a26decf071b792ea67838ba897f33c1c5fc4c079ea6301a5d3cba71819394e7838e529b873d5c6e14dcf9eae373a6e4cf551b9132d67a98cb49bc73d546f14d959eaa36525f8cf5717e137ce7ab8df29b333d5c6cc4b439ea620b25d9cf53105d2ed65da8848967b00ac1fa4ead8a0e332274cc3c91b513c8e791826e991b14c46464c6b8ab234b42ae85051d7d2af6698864308de18ca796c63b09323cb2596c34f1c5532e63168beb1c752efe0258bbe997f01240f68cfa955335b42e08d90979731242e68c34959312d425686469c8331341fa4f4d9e9a3902770c63b06363b82574caef15d12fee5fd862e9777328c7994bfb97f6188c31a860b0c862eec0ab86310c662b24316824d02a204c42148bcb155232fc3144aa98c6618c42148ac708812f2e30586430c4618d45dd863302ae18c42148ac90c5a2fec126815102620d643148e2d158f0f1c61e4bfb8c4618d430586431776055c3188633173e2b24316815102621b045fd8ac7171609ec3178bcb1a0a)) (q (ReplayFast.packedGroup 6 0x11647164f9d82aa3e747c28f9d1f3e18d40f486210c6a34d47ad8c649f3b187c7ce4b4b82ae18c45a58cdc9f3b31842678f9f069e0d5c1a38bc11f3a190c6988ee102ae18cc31884291f322de41b8836b19f634446c18c9b0ac62cdc5b7838719bb2d2466e4f998c66055c31884291a62133c1ab83471f322cac28083671d3d3e660ab86311f3215746968ebf19b93b8631a83b51c893a7e74f8d829827161c7b54f9f8c3e3e7c0f48f8518ca18d42128bda9b1336246094b439b122d0a660cd8919813d267a48ee09a47348c7a48d891ef2302a6e7cf791b9d3d567bc8f549ea7348c7a48f5298133d246044bff9e922ffa6e1cf791b852e4e6c48b9297e33de45f84b919b122e426cecd231b39365e6cb8d2317ed37166918d971b892d5e69188be989f36244a34b419ef226b25dacbb510ed2e9e5d388449ef72ed443c4e2f9a46230270ecd2311853a066c48948984b36244a54f099ef226ba653cf79136139ae5d38842959b18cc5668c3b04fa39ac71f8387194d3e7e6308f9f1e12187c1a38357069e3e7432186a7184a2de41da8d81026218d2612c50d0c3e0d1c74f8c249f3b133c5e08d651f3a326c5bc8cfa9e13318430f834706ae2f041a78f0919f62de47408f9f1c3a18c426783531c5e18cc5568f7b0c762d0432186a70c52313c12682c2989f05e432186330d4e0a341558f111c9235f408d4b418a62368c2ac4e818c1e3e7270ec1430c6a18942128c789cd70aac71683cb0586368413d8c329933073464c4f098c3e3c225ebc0ed024e2afc5eb4f0999363c243188e6b0c6a3dc464d834706ae133c6b286431e1218c47628e6b876a39ac21284929e13050c31a842518f13e7e30f8f9e9eff3dfc3dd4f9f9f3e18d478480d303d23192784cf9f1e12318470e4b4785da190a70ec50d099e18d41a78357068e2f0470e8b7919f6326c6b285630c8631cc1768c2f1892161c2f54f8d96923e3270ec4cf1bce3092784cc611f3e18d434784cf069e0d5c1a38f0916f23e7470e8b471c5f34cc6398b6f0a02156a5a3cc2f051a09341644e1d868e0d5c1a9834f1f3e18d434781430c623c245bc8f9d02f2133c3148c9b03da341c2ae8d2d1f3234341b78c7316de30bc70e8b47189238bc1ec83dd1d022d046278b571c59313e1ec8c4f19ca388c6bd86329a2718a45558d129933062464c4f09899e2f046c08cfb1936359478483710ac631cc1358e1c9e13133c6b2855d18e609ac70e4f9f9f3e3c247c28621076a2a5a784c621068e133c1da850d1bce30927cfc6251f3e3e141da8a969f3f3e7c1a78357068e2f0426783b51f3a3c247d1817d028618c46308cfb0c66326c0f581e508d610a47cc8d6a9f470ed454b4f098c862e1c1408b6f1a6630ba7cec4cf1f3a3c227d0c50116553e7e312868f076a2a5a7cecb2b0a023aba7cdc78516e93e662ae8d2d16922dba6b2cc511e120dc42b14f7181a63dbc7b84e3798e630ba784c60f1e11349e0f68d269d0b3a1431a4de39ef2257c4ad8973130637a45bf8de31eaa26bc62c8e369d37141c6064cfd8a0e33f260dcf7918352ece027811e9e2f319c3174c05875e18942494c1b9302306a6b8cd711e9e18c26cbcbb51b2e18cc6028e7b10f92ed65d38bb510863c5c3188bb31d36213278bcba7176a35bc4214d239a4618ba6c4cd890c763c5c6b2863c9b2f21dc6cb4d2b9a5618d2614c0d30c6a10746144f978236047c55a8ef8974f2e9c7a4c7ff16f21ff2788c62f078e3172609cf790c5e348c463886f182a23044688de1197a2e5c4a48f55128e2e546f58b8d1be2304c7884d659aca3d243144e059c0a2aac5b64eff9dfe358c0478b6c965b18bc2148b2c9d873b0c3144b439ef2257c4b88d9b0c5e348c4638f551306251c6f48b951bc637ac4d78df11baa233c4bf88bf12da30444ac886f12a2219c4328b5f1d71343e73a8edf16de140c2f24edf9cea2e2476f8b6e96a721cc43a886710aa1024782883e97a72fec7c7863b1b460ac41598bd316a618cc0a18631029618ac317842918d22cb47158d751d6e0f1c630817902352d4e2c385e097a73e3c31d8da3187618bc0988bd30bc22d646b68f1d0c7a14c431985fd1eb22d4c5b9842f078238b25e9c2b11f1e18ec0988da30c5e050c5e98ce10c6218f468785310ab22d0c3168dab18d218ca7cacd6d0b0e3c727c9cc9b0a623b2a66ac68d19a93e462148e2a9cb3012c72c4f8f9f16162457ec50715f934265f98df49f17050c3188f8b1a113e3659b8b6e9af7100c6bd4f8b8c5e36ac71684290c6534260a5862f1a1218b27c4c25103723c8a7c3c63308522fac64f4f8582a6034c0f48c649f07053c06981e718c93e064f78c7313e13dfe1c386329e33257c4b8897312ca3c644ac4f7d82622e926d6cb791b593dee0a186311ef618bc3168633085236ac7164ca7812a329a7bdc14b1a1218ba646c509191936b60698dad1605342631585091a113de64d58dc713513dde31d85070b122fec2f04f758c2a158a631c62d1782318a7b9c1410baa18c271bc9551baa25bc4bf4f678c6a18247274ccb8a16332a6afc1571abe18c2616c63116a230b2636c63318da3d9c71b4f7196f2187c26785589edf032c286862a9edb182c7574f6b97f6391e28685e0999f2edc19b8cce961f0a6c12382c495c72ba45714ea19d422c3c7654ad58c86) (q (ReplayFast.packedGroup 6 0x3aee0a6862a9e47051c3154f9d97820d3c7ce863d06a618a40248f231d763d140f68cfb1ede092c680863b17f616242f04f239e8a0d4c3148f9d0c7a3c8c0f6824b1a0231ac31d4f238c4618d27a2cf451e460d4c3148f9d069e2f04693863d03da32fc1258d01188a18ea693c1531e453d1630f8f449ddf0e1c7778bb89e8b3c8c7ce863d05fe04c41288ce11f1618ea791cf230c6a34d47ce863d069e2f047a28f5b1a5d3d1631186349e473e7431e8f2302aa0bc414b8f449e473c8c69386130c6a0ed454b4f2382aa0d4c3148f9d0c7a0d3c1ab834717823c8c0f6824b1a023e2c31d4f238c5218f431a86171e4632fc1788bdb083a3e22791cd5915493e2631e825100923e2467c8f2301ea371c2868bb319363cf2693cf9d0c7a053c1a9862904a62f041a78d2f01962de469382f303da3e0c0248357068e36b430c8f8b0c76061464c8d251a322b2c63e8d650ab215746d18c7305920a346174c7d8c5231f46cf8b87160600ac7024dad85fe09440988ce11f1618ea622c0cb188a0c7c6d64d019a0218f25d9c63d176634f41da80491e46338475a8dc70c7614247418cd71c853a0e31e8d6d1d0637fc57a8d189c87190c3088c511c852a9655286349c87371c0db855b0a1218ea7c4c2fd1f113e761a98629069e0d5c1a38bc11f3a390c0a982f71c7e14347c28b7906d631845cf816d0d1a18c46db86431abe32ec319842918da340c023824d17f635f407a8d111e0235047478d3f070e3d5c6198cd31e9931b631984290ba62e7c63683d31ec136de318860b1b6d318672181531f0a2de41da82f7026236027c2ce430262390c1a383571f0a31847b686431abe14345a58bfb1d15318672186331b5631842148e2c98c30d1c1ab834f0faa3e747218f8513fa38fc1a986291eda190c630863314ae0bdc60f8d770a1a33945328df517e638dc5e08e6d18ca032c0be89291e2221343cf80d1018e23ec14e81531cf63e0431888db049a0b0c7708f8f0c76259c799825f04ba37945fc81530c52011c7bb4bf9918e365c6628b91176a2fe46008f49174e21644398c171c3a234c6618dc1173230945fa8b8b15a209fc6558d71036e2ea44c58bff180e2cfc6878d891efe3022687cb89189a343a788c13f1e2218c2632ce431c6e054c6324e6d85ee054c2868ce5049a0b1271bcf9d068e0d5c7c28e3f1eda190c72182f70a1a0d4c3148c6119ca054c5e08dab1c6e0abc73680ab194a3dde17b86291eee3d946be8bbb1c722afc0934ca586a60d1c1ab8f9d1c863e1471f86291eda190c63082f71c6e0abc1568f8f0c5218ec1158efb194939b615682af193614346c08623083a3ce47368c471e7a2aa41fa863b1b8e08ac6a3804717ad38de721834706ae3e1471f82f717f638da736c6231cd933962d98ce49c6f3db471b4c619a0603b407a8bbb1eed3396298861519c93db62868f6c9d5f18447574e3f9c86050c3188dab0c6610a47164f859f0a390e1ab83470c6a390c17a8e3e9c87390c6b68635068e31841da86231c4208b47b54e218c76142418f84cd1d16388459a8be098c318d4630864317460ed4727863297473184321860d0c69318631a8c6117460ed45804ba398c2183431a4c618c6a31845d1841d076a309a630cc6103d205545878e4306a618a41a78bc1008e35841268e0905862b5c6148acd1676089c5b880ed1ab92b36630824d0586390c1ab8347159a10d46214c29849a35b46ac8c291ed52e8e31186349c870d1c1ab8f9d0c6a390c71f8155076a0d4c314824d1746309c6ac8be704de190c6e38fa09747188c31a4e3f876a0bac31386430a1a3aba7d0cc511d5e3e842ae4e438c6a3e741a9862905ea390c1268155076a309c31a8be70c86393c3194d3b972a3a046278f549c87188c31a4b3b8c6618d40f48c6105ea0b1461d83b506a618a41a78357068e2f0431d831f0b12144471085e516be2cec5b78e431a7610d41e58da11d72011c71f83871c112f9e6ac841d1e01390e59d8b5f1dc218d468583c7083a3c4472183ff0c622f9c5d180f915fe0f8c73085da9a17011c6854de58c523794607800d001e191260dcb9312de33044c28b7f18353dfe3dc8e9f1efe3bba690ca011a413d9e7bf8b6e98c318d46308643076a3d9c3194c618c6a31846b68d85076a1874646863b045a14346404d8598c23e7431a83530c5207a40aa8c65076a361430b8ea29b0b18d41758d8502aa011c12681e90236350469e8ad91afa3be47b281fd0c76185c6358e45185234d4164828b05d136166b68d850a1a3202630cf9d05d618d41a9862918c214c41da861d184e35645fb8e23049a3c02711c635076a187420e8c2699cb17f47458f8d0bcd2fde30e82c10a1a3ce2630cf9d05d618d41a9862903d231840aa824d18ca3c0430b8ea29e03011c7808cd69a1704bc6854c6183d218d40aa861718c1302e60c8b409a1334246bb4f79972e3a0275fc8671d722192552c3b515493a7e3dd8bb90f71360e31a861d18f13e666088b569dc30f046a14cd79a7a335a66ecb95189d30a66a08d3d15e63a0a77dc1191df5361620e8d849c13344433f8e0898c30d3c5e08c61185233ea6edcf7f0f7132ce6598c1116ae233c6f88ddb172e3a046f18c4f172a23ec6f54e399c7218a2780c0f5023538de69c850d1c6e3a2a547c0f51afa2a3c78086429f3f) (ReplayFast.packedGroup 6 0x2b5c5f84ecd8c5618bc2c384251d9a2ece6d88bb29ddb3b84776850d0a1e3d02776c24f16b22c4c31e8f4b1a5e34143144f418c5618bc770824f1e8218f42ce8b13189a3bb42f4863116c2348462d8db107f235646d94f418c5618bc0278d2f1a0a18a47a080251d6e348460f4cd582aa33527aace2b1eaa38b266ac61519aa0af474d863b1dee17f431982bb0c5e18542f885f318c63b247ab85e71aea312c68581b71eea18a431e8b851f19318e6318f269aeb18bc641842f1c5638b46ba86b31a4a2b6a66dc62b005e348266ac15519a93bd6315802f1a4218c463484291eaa38aa66ac6151d3618ec77b8cd50a1e2d6415e8c391dea18ca61ccc39025a336a77ac6150c5e3d5c127812f1b223bac1d7863d1aea10bc5894cd5849e185474d863b19aa04b415e8cdb1dea18ca66dc5a719b636d260fcc670c613356319824f0c2a3a6c31d8ef5057a30e277acef70c5e18540978d0b196218a4315802f1a4218c463484290d6638aa61ccc390b4e336e66d8ef4974b36045d28cd4984710a47154d499ab218bc023810f0c5236846a44daf849e18bc0a28d0b0c6218a42e98daf18462c4a6fcc0470c522edc77b8df89cdf04bc7374c399b6a30e46ac810f192233ea658c50d1eae3ce270dc5871b61362e3218ca316e2362c70d824919613c7e1ea8f1e9dcb2e647724d099a12307a6eacdd5183d35de6bb8c1e9b1b09e43458270983f307c17c8d8c9c3b21cc7bd4dcd907e2e9a680c63d04963402773cc9b0a620b0a5dfc7850f0e2efc7734c178c6a0ebc7224bef97de18ea6a8cc9b03da3542654c1e51951330620e8c2697272e4c6604b45884a309a684cd090c853a3631e898b1d1a2d127bacdc7037a3dd27cac5891f2a18ea6e4cf371b212fc602782511f2d3d067a08628968b3d144be8df318162d145f84dc39b8637225f8cbf11b913dee7bd8c16976b2ed46e64ca79ef637325d3cba710b5301e5d388589cd739ac42c4bff97fe301a60ecc1d194d305e60b8e1c9b9b373470e4c15982a38ba6e5cdcb1c5d300e6018f48951f03b45474d459a8a3c1a5b2c50d16c93bee0898efa9bd337a431a4f099e1218aa79ec6211e79344e5d7862e9a530cbc6944ee19dc218ba631c34918c530b65a78c2c95a72b4c31a4e9782aa3a5a59ec02916792a9e5538d129eb734d47ad4d2f9a5e18b25c2c35f170937a62358bd89657233c42a8b2a9e1314347074f1992e23c644b34dd592fe375478489831bd2329c6568a3d183136f628385e29ecf2e246264f3d8a1a3cf2612cde9194d2e665cc8c249e631ee47988f6695ef32d45c64d699ad22bdc6de4d259a4a18a26cdcd9b16fe3c2c4c14b959bb232f46f58b949a532edc19a8d290c7931d676485e6965721bc7cc4ce98c6a0ed46744bc38a4614ac5b74f439e863e743174ee597ea32ca7cdc3030c8d30067298c011e9220fc603883517fe04ec7cd4f4385f23d0a589c59d0b5a2dca790c41d1ebd39c65b98c4d1ce134ae2c485070bd93e2608a887c9ab72dbc7648d5a9e870bdc7a18f890c6618d4695838f08de18ac6a18bc105720adc1758d2f19f618f402386290c5e18cc31a846f0bde0d7c7ac8f2116263b927a1cf4305ee18d27a1c6331f1211bc7a182eb05ee0bd417886a3124e2f64722862f178218cc237862b1a860e3c697863d1ab2295c5328d8d178637d44fe887d02aa36cc5958c751dd12d963158bc116c93ba64638d97131618f42128a3d1dd223ec31987a10c563a6c6338ee10c76259c31888db1e1a33147898b911e922e9c62f857f0b060fcc1f48c4d1cfe3afc426883717122e6c5da8859107e373443988551c3a372c43788d31c5e304466188d116ae37046f088cf173232f46f88c25172e37ac5fa8d3a98bf18f43158c5f0bc217a466585550b92348401286291aaa12cc78f8b729657326c2a88c631656172c2f34c7582aa35646d98bc10c6611bc3158d43071e34bc52b8a651b1a2f0c6fa8c750bea2d547708c4c96ab18cc2fb8c5e96cb332c2838ec91c2218ec1a580250c5131d64c5863d084a28f4211841b1dd227f443e87a10c5631d41f983e9109a20dc5b24c758c6611bc582863d074e18ac5e08c751d1e2d5474d8c671996153c2aa8ec90c7618c46908c4f18b600941fc8e27176e130468883871c49389e713863c96cb23ec4638d970b0618cc2bf8ebf176a373470e88d31ba62e442c489671cd621644398dcb1c5e23446ef8dc1173230945fa8c671dc218c446d8e7f189a3c346f08b9b16ca2e247898cbd1a2e3d245cb883f1d0221545a14c5f98be2c1c7644e279c4e384c57d8ac898eb18cc62f85e91dc2153c2e48c751a9d3d0e17b863508de2b4a790c5830b5a3c82766c5a71d9a18f4767c3fb1d9e0fdc75b862918b601247a14bb39a4218c27c4c2eb0c8531166d88d209e8300947a04d218c5619d47084dd19e623dfa610c5ef0bf93cf629884cf1e792d066008f489e272fa47894c199b9e25f45f98c191bea2d046108d771ba2299c7748d209dcb190c5828ee49a4336646908d8e9a872de40658e44962718cc2f785c908de2dcc5898d429eab2f0475b86b31d85313e0a2862a972b2e645cb8b95184a3a046278bf51ea932fe64d81e90ac539f62988e7c95ab3c3c5c08f80959f2b3c56a4d279e923c4e6008c030faa3c4c5ba4f459baa3c2265acbff1969))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c7828c4d11a62d646e6883f0bd2330c28288731dbe2d7c6e08f811b9625445cc88d1174225746f08a9512e232f44c18f79184a25644b6897f1e8a37cc5008dc317e636fc6c78b9d1b2a27fc6cc8c0b12fa25a44aa8cdd1bd637c44678f9910de215442b884d196a08cc3ea80ad15d533b63178eb7079236cc3148663004a04846768e3899c33834317824d02aa36ca5d8cbc11c192bae08d811f15d62ec2552cf370c3a2a946708d5902962f62670cce1158a31a43194ac58c5e09340aa8db2957f2afc5628e0299c33cdc0a38630954b2a942358632954b3cdc0a386309dab18bc5e08ed49f273c7431d4f378c5e18ac7ce8f370a1a334c71983ef1c193cde178862b0a1a33a4317862b1f3a0ed47a8863b0c3a3cdc7518c310c5208b41268f931b913cde3158f371ab204c45524f378c5618bc79b8f9d179d3cde31583b50c5e3e7430e8f510c763cdc17882f7184e3c241f88f6a9e6f33a430e824d174a08b479b8ce10c7a14c42868f389ea318ac2848f509bdf37c46f788db1b3a35bc57b4dd79b2e33145c88e5318022d045d38855194e21d44698dcb198623446e08de1173232f47bc895f1bae35a44378f99119e37c46f58cdd12b625cc60d8ded18f636745c68cb5181220d409d87849e2b10bc78a4e519ca22eac7074ce98c3618bc67484251ebe18ac7ce8e0d19d22de467e4ce999d23bdc5d2861b179605fc54b4ef78c362f2c54b814b0c5e18ac7ce8e0d179633f6317861b1b562a5a5e5cbcb0c6536d60aa82b719f52f2e5e583b50c56186c31784251b6a33f42c3863b19a636c42878f430c5605fc6f486311a42019c54f86289b6b10945e583b50c56186c0bf81471bd218c25e5c3b519d205545e54ccb81da03d45b84ce98c5e0f1c674817d0c3616a46658ce90c6636d40aa8ef7190207a40f6863d05663cf47aa8c5d0c6132066408db502aa308467d4c818c6616a4210861b180a320470d84109843186c2d4863308422edc02784110c7a39f422e8e2c9def3bdc6108b469b6b2f047064c818726383270dc62f08aa116c22083950bf933a63178ccb0842186c5ed86331bd218c467e8ce90c7618ac70d8ef11a42143c2c38c809eab33f431d8c4f1ea9332e31783c7199618ac0a3863118ba18ca665c62f078e3e747064f9f9f3e2f625e5c62b17962f040338a9f0c512f2e317862b0c362e942c38bcb199636d42128db11a42052c3188de90c6536d62c38bcb0a0e18ea5e5cbcb0c5e18ac30d8ba50bda36d40ec8ebb084a36c4690814b0c622f6422483fb049a36ca6dac425174a2f2c31d8db50c3618ac7668cf503d2135467c863d1e5a18a4023829718c533e60278cf91d6e3e447064cf58c3617b477b84d519ea37e42fe856315b62d7475b8b67166e2d246978e2d160e3bf45b7863d162e38645b94ecd974a05343154db59b6a169c31e8425009e3adc706862b03da3e425e5c62b174a2f2c66585070c763aec7668c39052e33325e5cd590c5e18ac30d8ba5179638ac6a4863b03b2161c2f68db11a4218c40a5844317b1352630d8abd1ab216142f6826d026209ac0978bd9184e0ebc6a44bcb8c5e186c55e8d590c562e94136813104d604bc5ec8c27071e161c2f68d490c76076477b8db11d9a34842fe863118762f2a6a4cc491a92135467d8c9b03d2158c2ff82b318693e4630d8cfb071e052c6134ba58c5e33545d28635029e04c45e08f90974b2e946418617076a3dac2868d6d181a18ec74a8f1d0c7a14c47a3824d04dd3a566ac81311d29303628686171819320e6098ba58c5e33545e0862b00ce38341e4862899ab335431a814f026209345d24cd599aa185c6418d071efa31ac31d8c2b0c52011c765815518c53df63178c831f3a3df42868c8107da38327becc830c5e3e74706862f049e3df46c14d079906185c64d81e903da0afc1da8f6b0a1a18f42ac8d071ada3bb45de8d591d293bb630b8c811ada3ce2641ccd519063bb40aa8ccd8c2e3bdc6664eed9dda320c58a86170c5e326c2fe8155057e30e46d98b071d9217cc3194c398c2e18bc64d81ed0bfa18ac6658d59026230e4613855516d234843188de90c652da60128db10c5231345b48d549ddb320c30b8cd51dda055477a4eed9906320461c8c4d0c2e326c2fe85f10c65320e58a861719060554776863298733b843194c8382aa320c58a862b049e185c61c812f1dd618f42ce8e6f1996336c6d786311d8217a2737c59d0c56185c6d785e69907055431586171906332c73785e699072c54641824f025e3bac31e859d0c56185c66d86311b5e17a4760cec11899320e2d381ed0c792c5631d86171d353bd677b8ccc9cdf07b431e859d1b5d318e67d853b199b17f41268c3b059137e667c8df91999335666a8c629f2318d46c0868d0c663e443184c638c6a053c15d8131174b18d45d2862e99ab18bc30a8cd5057a055477b85fd18c618ca66ac1550c2a3a6c31d8cd51cde3bb43194e6f849e18bc73785991dea3e742868e0d1c562c546414ef5849e39bc2d3863d0c5e18ac0e98ef50c6533560aa862f0c2a335415e8ef70bfa18cc631cee118c617c42f98c4d1d9217827aac62b0c5e161c21285e90bc236c42878d210c6217343218f550c7a133c2e38261179634d40b88bd89eab18bc6d88f55088e3b3a66ac1550c2a3a6c31d8cd51dda18ca7a0c1b71e3a) (ReplayFast.packedGroup 6 0x2ade5598ab71c9533ae5bc8ea31eb633ac7198b0911b6040c426862f152e020c3c280890f423adc613841d10fa39144938e2d195e39ac6248e4b15663a4c066862d19b218a407a8ae1040206e47448d41058a0b0c5798ae91d4a2b946654ae181ea2b846a38d8b08de18ca749cb7919d63a8c7ad8e331d6e38345838927184e107443e80890f42020c3c2862f152e040c4268b0911b639ac74985e116522cc45b78e2d195e31247258ab30c62108c52b8e4516323a6c7c0863b1e662b041378ad91946190c695863295832b0431d89fd1bb62acc6248eb71c5a2c1c5328103109a231c31780890f4202140438b791b8e09940db863d1a662f0c2ae85ff162214fc3218d0918ee35f456f86290c6623ec6448cd91cb6115454887d5018a219c7b48dd716ee36ec7cd8bec9d2735b42ef8e931d4e369a735ceb7160e383453288c71b2e295c2f38f2f0bd22ca44b38e931f2a0fa46d38d3f13fa18f44c588371b8e3e0476484ff1cd6376c2918e751806329c5ba855d107e234c2a088551986190c68488751bba35f46e5862911a233646f087d51bdd2c26722846b0c6538ce72281470c6211ac3194ceb8c5618bc7ce8b7919d60bdc6138e3307d62c2a675c62b19d60934751850d19622f743164ceb8c562c2c178862b0c5e3e745bc8ceb02a2309c1f5850d1c1d33ae5bc862b1d4618bc68f8f9d1c1e33ac1268cb10c5a2c243148b0b1f3a18b45638e631cae3854161853b1d6933ae126829719622f743164d1f849a18bc3158cb11f3a140c68f8e631615347e68f8e2a987b32c4316862b0c5e34145858bd1049a3e743148c3d1c562edc68f4d2b8c6a18447274f578a0e3d5c6958ceb1bcd32be219863296b70fd41fe8b5b195d2c2e3178f9d1c19313e7068f9d189d39562878e549727055c71a4c41976e02f468881ed188137b66f68b929c6b38d43188c670c65344e7ce8d129c6b18c43198e9d82aa36ac1268ae31b6635646424d3d9f3a18aa681cae318a52d3e5a78b511e0931664ad8c589943328431a4e0795c6391264fc635076a309a769c6430c6a18cc23781669d53011c7544d379a6e18b26bfc1450c55361e3058d869e2b3c543174e5183ae3942650c41d19412d4e6038b529ddf0e147774cc1998218d2739cb791ce53c7e2d88f1e98cf319c3174e018a1e38026d9cdb30c5d36ae6d5862e9b4336843174d2795c62f6a5f4cbe91a4d321664286349a5334a46bf4c0397d22d046018ed30fa937be65a8dd91dc93e761a78f9d0c5935162838d4496572ffc5958dee9da73b4c5ba4b6b96d6327a754cbb700963aa431e4ef38256097c13b4c2d985a3bca611cc230c613d2e316833715db18b42998f24969b2d342fe4d4b8c5632c46a54d878a0a361a571c6230c692b3e7258acf15c53b7676e86429da71eec76987b89e7723ec65e4c5992de25b462c89549c7718b471d852f179d2d8e1988b62979f18b45b7852719713d1e2678e5c9d533aa43164bdd8bc22f746d34ea997d63aa25a6cb4d1c2d3c664af8f189dcb2e447724f17849a32c40a386310c4605547428d59196218bc6d981470c623c5c3194eb3876a3912773c98d034e262a739cbb71ce532c6317862b1f3a38cc6588ee707e20bc47b54cb19dce0bdc31583b51dce0be46134ee78c562a94311850d1dce32c40a98eb31eae09341634eb39d662a9465881531dce18bc3158f9d076a14343118f510c7609341628c9b1e8e337a658cee70c56188c55281551d66093474b82c5058e326c6588d5918f13ace31583b50c4605547738aa51d6609341624ee79dce0934317862b1f3a2f3c79d862f0c563e741da8f510c7604c47998aed1c660c5c3148f4b1b56188c0aa850d1c0e340c69e80f51afa332c6a386431d3a3d1c2958e3516163aba773c62f0c563e747198ee70c46391c1f88c789dcf18ac1da86231e7618bc7ce8e33062e18a47a8863b0a1a3b9c5e28c37155a04c4126822d1e962f0c6e44aad9dce18ac3118aad0c653b9e3188143049a0a5c317862b1f3a38cc18b8629076a3d4431d8f3b1e9608b431181550a1a3b9c6e48d59184d3cee315850d0c46161c2f0862b154a188c0aa850d049a0a5c79d4aa5954a18746748d59026237a43194aa58c5e2a9430e8e9b0c7633a47518631174a3cdc6ac8ef119a6160c2bf8e7d0c7a07b4680862919b234ba73ece7d192618ca5d2c61d19d23a8c5528ba50c3a33a479b8ed51ab204c46488f431d462a7c31480471b6933a63198ce918ba18bc1e386330c5e2a946748f370c3a11ac2148d43174a3d0c7154cd399a6391c6564f69837e3da2656cdb10a1e3482674caa5049a18cc79b861d1d363b5431d8ce908de350c6568f590c7a06dc0f68e910c5233646974f598bde18bc2988e7d1eb217f466a85ad1e8633dc7384cad8c5e0f1c6d982b919a933a63178aa50c3a3a6c31d8f371daa33a412686310c8632b40db8bfd1ada08ac7b58cd30a1e33847a18bf1083a3c846224bf182aa2fc2656c62f0c3a3cdc31986310c7a32b41e3841d1cfa05047cf4cad8c663cdc3188f0d0c5e190c31e853119c23e743d08be91a4e33a4552861d1d3618ec1268f431e6609644c58cad1aee259c76a88fb11b6295c51e887d19aa03340658d4313fa249c6768155118e3b845838e2d1b2e115422b8459198a219c3dd85fd1eb22e445da8b750b5a)) (q (ReplayFast.packedGroup 6 0x7b431e862f02aa093460986350c660b1c7708c4d17122e3c4638d970b0e23ec71a892703d22fec4c589fd14ca34445dc8d6711b633145c88ca10c8634247588c7917b21e846bf8bdf109a3004603885510e6387460a88d311a2330c6f08dc1197a2e647bc8bf51c7a0f245c28f81168621f419a8df69c7b18a46658aa69d6305546ac841d1aae34fc08d825915ba3ac2650c6350c660554650846f0bea2f6471e84091aad350631a8c911ab22f726c3c06717dd338e67186329d5b3ab431d4bef8a1e141c2868bee99c730ec3218e35182618d46588b0917f6093431781ed0c7a07ac0aa8ca119c611bc1da83af17b235646c38b850a0a2d6474d8ed50c523a3c31d80471a823ae40128d111c7a34840e58bb89b0f2fec60986350c8611bc61d824d1942338c5ec8d5902aa36cc5828edd084a0ebc6588d87008e019c6a08d1102360e1c54780f51c7a3d94619863b0a0e3a3a6c3c62f1b0e35e42178caf18762c245fd8c130c6a190c237824d19c62f646ac81551b662c146288c6f1892353c76e842508360e9c1dc83af076a32c471a8f2b03da18f40f28c9b0c52332428785070aaa177c31d8ed51afe3ccc708825719de098c62d8be51716128c1fc8e5f18fe389c0b48e4b176e3b4c5578d1099933a3c6644d7997f6304c31a864308de09345ec8d5902aa36cc7164b05987618bc2188b051af1361e61d8643182618d45fd862f0b9a11cc6c38c6f0a823144216863319c6321474e854f175e2f1c62b83e908a53d0675e8cbe982738d40988155028232c43468d80999333246778f32961305545844ceb87963832584c24d161218ca751cea319d6046a584ce35161205046094bdb828238d2609cc1316123b5455282c518760b0c5328635124e188c5ed8f41184e324463c8bd91d0a0e9c1dc8e7319f6382c54987a11a6a11bc236863111b623ec3218f171e1a295c74d8d090c76259c6bf8ad115620b3c12f825d13de39947688d210a1e074c0e781cb1caa2d6474789fd1d3e3afc5508da11b652a864638d9711b633145c886311e1a2fa44268c071c3a234c6618dc117322fd443987d51802215460a88d11bc232f47bc8f191b363b846268ed51542369c69780451dce18f46b18d231bee21f2732caa5058a18d431786231e822f642378643058630ec5848ed51826249c5ed8c2719220e9c1dc8e7319f6382c5498c790f4234d42368e850c62236c47d8f171e1a3a6c31d89671cca35fc7708e6715a22ac416789ef04be2fa44268c0714ca295c68488c71b2e33145c887d5153a023c0488c870f7634846008c5b1b62009442a8c4d0b0615fc3148875182a3afc1e48f7b11aa23447068e2d07fa330c6f08caf1a5e370465e8e770c7a262c5cc8f7918fe37dc5c48bf51e3209fc43e8a951dfe31046918267040a27f2558caa514ca295c68486430c5e3b847998da11c1a38b45508457156239246978c491a2a18f42f38c4d16ca15442a78b7c9b43043c6d04aa195422fa44268c07118e365c6628b910faa18bc7708e0d160e38b422b84550f76219c5ba8c011c3a21cc6978047022a04ac42a88d30c7a262c314887d1ac63054661835f16562e844688dc11f0237ac6f08b9919ba32f44ae89551ef225c44b48c591b3626044c28dcf183a3a345c483151c812b4633a86309e8318d420e8d5918262a9416186230c5e36cc63386311e2e3a6c31d8f410c7a3ccc4b38a5716123c345838e0d0846106c1628bdb1dc2249c76a8c3b028a19d44268ad11c8a305c1d38e7319f6382c023862906be3cd43218b2f1dba31445e18c8b1c4a353c71e8ac9096612b46778315189a128c7098b1b07f13cd631a8623154a18bc6ac8db318ce18c478b8e9b12ce249c463841d10fa2c2c3d08be9180e329c4698d9711b6330c6ee8b9111f637045cc8bf5160e3e0460b87d50c763d044c5863d1e66295c7168caf1dc230ec53282d105a60b3c1658e771a1231dc5c5822b15ba09fc79a8d731ba23bbc4fe8b5316ea300471e8dcb10aa354c4688c4d1e0a37842f48cb51dbe32ca568caa50586231c20e887d0c5e35646d98b0b0f42319c3188f0d17d205144268c07194e234c6cb88db198637745c886751e6638b46578e0d058a299469a8e6508de115c22a86431a1223ec3dd8867059e0b2c73b8dc110e62e646e58bf511a2378465e8f791e32366c63b8ad115ba32ac08d80431546310263bcd5918ee2b3c5598d7298832a941628f33059e27bc12f82c31e82262c43e862f118e08ac13f8f351e0227f43148cd918821f5477f8d2297b718d43118aa50c5e2de406680c9018a2f6c7518f5b19c6340c6608db30c8638345838e2d1eae32bc31d8f330596097c12e8087010602146758e4b023635cc0218acf0c8a08ac76c4c139612304c065861f0c6a10945ed4c1396122a9416185870c5e3b5414b8c131cd618d431084251d3639546428bb30c7539ae0a08e34961318bc3158cb11f3a18d46d58e0c98832f041ac8e0a9a5334a46204b2d828618c40a5862b0c6638d4596862c9c6718d40a88ec4954b2a9471986349adf0fbc7074e7b8d6638aa60acdcb182a21f473d886e99cf2de464d8dc7040214346734f518c563e747a84f53886238aa63dc1311ec936763178f9d08753d1e3128f46971b30245c68d9d18f63d4c6b788da9c6736ac585862b028238d259ccb390bc1) (ReplayFast.packedGroup 6 0x30ec6ac84251e660b4c16782d105963c8c52b8d0919b238b46dc8c670faa32bc73a88db1cee374c5c58c769ba7301c6538dc511a6374c5c88bff10aa21d460a88d11bbe37045cc8bf51bc232f47728f79196a378c5a78cdd1d7e2cac6f54c3b8c5e39a41758b090c6a32c47978e351e56361c31485070c76143427f850f15c607b431e8c9b0c6630ec5ec8c270a9e36c476a8d209b630f246d88c5b0b0638b46dc8b5b08ae2df2698c2eb1cd22c24283863b0a1a143c71a863519623cac31781ed0c7a18cc20e83c71a4e361c31483351bee3b547088db118b6160c5ad8e2c9cd338d4734814519613cbe7978b930c6a188c7978b930c6a34c46fd842517b137ee7978b930c6a34c46fd8e0719620bac0aa824d1c6a3b540b18161157a2f6478b8eb3083a3a6c31d8f331d3e09746908ed10086355c54c8d109c0f3cbc5c98d3116f2381a797cf2f0c6a38cc31780cb1b5618ac7ce8e0c9c6738cc797c63319622a9417581551e5e09341628f2b0c623a746334f2f85d633047978b5916e5330665881411c692dce3148b7319622a945718b0903ca019c0aa824d008e0b1c66082971c5a36745f78e9b1d6e38446a0863b17aa321c5558d1096e72b8c65880250c763c5c74d4b599e5e18a431784290c6232c40a08ae3028e10bc0338aa505d605541268047058e3a6c31d802519822fbc5ac8e8f0bc22dcc5c78eb118f23a7c7084cc195c62a940aa8b7919823a8a797caa505d6055412682c51e5e2f6c5718c9701563a8a64bc63317b62b8c552815505d6325c31e824d0c5e39ec21486311e2e0b140f48cb117023cac0a28e9b12ce249c4638f2f10fa21340f58b851ba2394c66c87d51682301c65388d31b2e236c6618ddd172230ac3d08c0110aa21d460a88d11bc237645cc8bf51e763de46548bbf16ea3b547568a57085e2b544fe898b14ca2adc6ac8bd908de11546bb8c3510ce23ec74f8df504d62cac6f58e1117e633746d88f671bc539ee3178e7b1c592ade3198aa502aa0bac64b863d049a0b1c5ed8e351e2e0b146588f2b11f607ac31781e9170a374456a8ae31e5e21f45c08c9b118e051442683c919b230ac7568e9b1daa319c71687d50f42259c6578c011c96215455b8e9f1c22316c0128e991e6632ac6518add02362edc02180a71b353a7e28781cb1d3d366e134825f04ba249c6cb88db198a2e444268e531682301c65388d3198637045cc8bf510ea30544688de1197a3de478c8d9b14ae2b8c4fe8aa505d605546548cb11316299478181991a122b4c4a7845510ce348a55bcab71572048a5edcbdb19613cbe55282eb192e18f431783d1083a0cd40aa824d1c5a3cbc65882c5195e2e0468686311e56392c0a28633085e313478f8f3e9e5f37dc3194d0d8c5e34347164b81954a18bc0aa82eb049a0b1c64d8b811892325c31e828d0c46179c2f48f2f09fe18ec6118e011c5a36e47af85bf0c6631ec2178f9f17b2309c22b854f16fa3132700c3c90c5d3d7e3178aa505d632c40aa824d058e0a343118b81189217a4797863b18463d7c6b685e709fe380469c81eb03ca38345d88db906b23a5c6a88b6d0c662edc1838c671a2218c40478093028a348474c80211de63da46c64c239ab2170c7994d518c5e2a940aa82eb049a0b1c7168cb1051a188c62485e90bce325c31e863318ce10bc3188141189a309c25985551aa1325e552815503da325a5c0c62f154a0bac0aa824d058a07b431e8b8107a20cd4611862f154a0554175824d1c5a107416281ed0c7a312431185e90c6637dc2178c4c9d2f0a1c71a4b81970218bc1e48e0c97032a941758155049a32a4658887d058a07b431e8b811d2e2dec63a8e75164607ac7bf8bbf1316231c6cb862f13fa0b544f782d7189229947ce86b306b21e843ea8c0316ea2ffc5d38ca711a6308c52b86230bd23cbc4b38e350c66319c46d8cc31bba05144268bc91a3615fc70f88551a123afc4938875182a2cac5c888d111f637845ca4e1f8196304a611c2830c66319c3184c758c5e312463a82830c66308c31886b318cd31d63118c74984718bc1418c2296f72e143174c23984618ca5c0c2eb17022c240f281eb16da0a1c71a4ad3918e1ee47298b41109a301c569887d194e234c6cb88751b9623446ef8ddd0c8618bc31e8629170a2b544938a5707923d3c5ba8cb113fa262c5528a6518b63b4474c8b7b02c6387c0fd8d0903ee0b541678b6d0c660b1c5c08e0d18ce3a6c5ec8e2d11b6259c20d8423195e37847268e4b1bb22aec6558dc70ac63b2473a8ee5196a302441b8dbb060a389a781c2db04ba0b7412f8f029e83177c7a04e9f954a2c240f6863d03d22fec317824d0bc2304c3198ee1189a2e244638d971a821f542c38e8f16b23afc74d89670c76179c47d8a571c6a249c4c589fd03d6079464d8a6516da3a7c5c08e5316822ee4023862907922e146158c67189e3e043d08c0111b621345d38855198a21cc70e8c151722234c4688cc31bc2370465e8b991ef22fd462a8ad317b221f46ac8b431d7a3c6c6844c558c6a2a9458481e917f618bc1268e9b12ce249c4638d9711f618cc02386290792319c46d8cc517222fd40f6863d170a3e042f08ee1189a2e242c385e718923a3c52b898b13fa299462a846f18e6342465f8b431f123af25dcc7d5154a2c240f58e9f1ca62d040f28b6d1702))) (q (q (ReplayFast.packedGroup 6 0x32c41d48f6b0a1a312464a8f9d028e383c1f58e0c9ed714346588f6b049a30f45ee4f6b99623e7417b82f1192a3dac1f68e0c987b32c46ac817b192931263178c490c8630f424484871c8e35b40a8817b165a17842f48d1f0b9a3692624cc3d0912391c6b68c49165a1782624ccb1049a30f420e817b02a2312466c86291c8e2b5c2128489090e0bdc7cb85070c753e5e71a8d6d0d2608b47cb8b39176e012c28286331a6e18f2624cc3d0912391c6b68b2d0bc232c471a8b2d02e2312461e8489090e107466382f7049a391c6b6815102f6347c0a08631158e3dcc2e985cd1a0a35343148c6717a60b2461a8c9b1afa385408d8e59193a2edc31e8b131699319e318817b0586326c6338e14958f12242f44c49987a12247238d6d18922cb42f44e159c6a38547318e0c98cf32c41ae834919b218a43198c6708522b1c6168ea91ace175465b85e4987b32c466383af17f6124a663c485090218bc5968cc71c8e05446b685e11672120c0bd8105187a3d8c6d24cc782a209340bd8e631d6e0f1c08d83c90c52012c31e8cc70c560504318846b0c65331e71a8f9d198d391e1268e351962391c3118f1702a205ec68d8cdf05ee371c13b8f931b2234b46a28f250aba141431d8bb71e3a18f456183310c5235f431786430a82314464e8cf1161a33427c9ccb11a360bdc596862302f614cc31e8e9b1f25346e658817b02a23c5c7238b2d1a3610942c38c050c7a3d2c314804b0c46304c3178ac71dae149c2978b39160e2dba76bcc050c7a18a43118ed70c762cf40c28cf29e9733646584c059c6a32c4602862302a205ec26785331e963c942ae8bb71cc62b0c1988b11023e2d8c3148ab51b520fec07a8b1d15f2364c2a4854b0c860bdc7554d1b9c8e2cb43118f1702f6346c71a8cb11892337c12682f71b8e09dc5738f950c7a2bb41988629170618ba7cacf1d1f2a36f431d4b839c6a32c412681510a662e0c5db8ccf066e332c577811e9c8f2cb45fd8e47084a2f3474d863a9c8f2fec723862b1e2e124c0a0863108d618ca723cbfb1cf2391a68ecf9d1a39304e3118b2d19620bdc126850f02f62f7278bc3af196139e62c38e7919bd32c63168e359c6a32c40a28f1699633c5c658813f0c693c5e78b86430c16304c78b86431e862de472786329e87304c7a1863b194e3a6a7a1cc130c6a38d478b86431e860ed472786329e873d0c58481ed1936304c31a8bd9083a35642128f6502aa09346d9841b0846350c3178cb11e2e190c3198e4f08de3a8c1d38ce31daa3b845838e9f1a42316c0128629170a356c62885f718de353c7a08cc919de095c12d83f90aaa2e2c2518b711c4e2edc08f8ab502353d0e7a1815517b235641268db31c192f666098bd90c65350e6098d4317b218ca6a1c63d0496304c31a8cb11e2e190c0aa8d591b6618cc727846f1a860ebc5d88d2e97b318d478b864308de2f62609c2f7182633045c98e1f0c5635b417b8b091e2e190c6738cde99832cb470f8e470c552e4e70f862b165a161c7234e1f85ee387a78bcf17165a0bac78b8b93198218bc0aa8a57154a36045bc80cb1ede30c47a88f2b0c752a960988f169e573cac55282eb1e5e18cc78b8e69161207b431e8b93198224a46d5862f053a38d40f58f4f131607a44fe82af1936213447d815514ca36045bc80cb018e034405780a31ee23dbc4638f510c561e7c3ea87b91e66365c4b38f9d1a262fa460082d304ba097c16782cb1e2a33ac5d68b2711b6301c42a8d091bca27bc6578cc510ea30546048e4b17223dec46a8cc31b822e645fa8f3f16a22e2475f8d889e7f313479f4f2b85d63c5c5c98cc11b5605546ac8d8101962c2c3154f178c6a3c5c7978aa505d639a458482af02aa3cac6ac8db30c6a1094601887d0c5e2b8c6988f470faa249c14e8e3503d63d3c0f6898b0c7a07a44fe8c9b109a23ec3198a6514ae3a3c2f08e9b0bce35b47948d3f12ce3ce4780847f05a60b3c3d08629160a34244f788c71dc2319c5f48b8511b6374476f8f309e573cbc31a8cb10c5e3b541758b09055e2b8c6988f471c6a3cac14e81551a4e327c6538e9b1d0e18ec75b83c91b66368471c86291a2200945558c871c213a1e7348ca71a623a1c6424ca79e2e18d2642c927154a3cbc319862f15c6321446d88fb180621f4734884d053a38d41758b0903d63d3c0f48c9f0f422fa46038ca71b8a33145c8863517b211bc6bb82af1a623d1c3ea81ed131618f44fe8a6514ae3a3c2f08e9b1bea3afc2c3896717e621cc6e588c71c5a3b8446a88d108ae31346618de10f762e246e08cbd16ea2e647bc8dd316562fd478c8f0f15aa37ac5c28cdd153631645c68ded1ba9300e79786331cd218d4658862f1daa34c41758b091c6a3cac57181ed0c7a0a740aa841d078e327c6938c031d0e3a3c2f08e9b1ada161c31d8c3f1bee2edc19a8d290c523b8c77d8e11154e321a7a3c63503da18f40f48c9b02aa02c46488f47191e39741d78d59083a18ec6e38d9104563e5a601c6351c6a051c6584ea39e2e18d2798cb751ba534c655282eb16123cbc31a8ae3055e05546988f3101563a8a798cd3110fa2a94797829d1c6a0bac7348b0903d63d3c0f4850d0f4218cc28284ff1e622dd456a850712ce18ec601863519623cac493862f03da262c31e89fd055e213447d815514ca361c31488c70792) (ReplayFast.packedGroup 5 0x18ca68fc2eb1a3e18bc6248d591bfa314c66c8e9b0c5218ec1268bdd0a0a13fc319846b1d4218c465c8c9c9bfb31246fe4bfb97f6314c59686349f3b3e745f14cb999722fec62981430c6932e665c86351a3e31c43178bfb19722bf454b863d0c6634dc31a8f6b0c56347c6ac825316422c8c5928c951c9e2f3c67f86430c523ccc0128ec295fb18ec2c48afc997304c4319862f19723e740a0862a997334dc0a88c4916422c8c65c8b7905ee3602638c62f16462c946388ec516f2383c72d86289c1f3b145bc862f1c1e34745918b2518e23b6c06c863517f6314c7284edb97f63b6a68ecd1d0c55383e317863b1c1e0094015862b1f3a3692707ce0f0c5e2c8c5928c711c5218ca707c63b1d8a383c598862f19e22de46248d590c862c8c5928c711cb62c845a28f65049a096412a8d7d178218cc7548121157e38e25e0cbc11f2d33c670782eb0c853b1670786430c5e2c8c5928c711d8a3124678824d05d6356469e8c8f1a3e2fec31d8e5b1ed63d94314862b1afa009433a8f97178238445f78d910abe3d745db8af09f2f347c5908b231d4218ca69ec62f1a7a3b145918b250c6632547cb8e470c5218ac68f8bfb1c6a314c5e08d21004a394431d4cf19d8a31243108d1f152d3b1670786430c6a05440ab8ec49f2f2c8c5928c71192a3e5a707c6330c5e2c8c5928c711c1e38a65908b230c6a054409882f71b0205045bc862b1f3a32e2707cc4908de37f27cbcf971c1e38a2723ce4719e12cc65988cc716462c946388e171c5230f468f862b028218d2598cc950c652cce5998b3119752c7e5908b1f0c5e32747154d818d1a360269ec50f1a7a35b45fd85e099e33e746784d6d8a1e162431d81d30c563e746b686351a9635ba6b6cd6d1cf134f60e88d3d0c763e2c31a4d6f9ade2c2a6accd59192134f60eb8d4b1a7936963158da51e1138465e08f9d1c21323e2838c8e9d872f0470786291afa3b0a799c2eb1e652d163108b449ca3188c74d4ec79d8e18d269ec1d71a7a3942629cf6b0c56314c0a3863098a7312468f8c530c65336666c8cb09bfb37f46584c91992232c271ace351c752f3e71a8bce97bb2f746584f879f0e32c25f1ce3517c5396e71a8e5a997338d465c4bd197a232c25f5cbeb196133fe71a8cfe99e338d46784c9d993a32c2647cc8f196131c66388cb09c5338d47144cc7866e32c269bc52719612ce62998cb09f2f0cc46584ad786ba32c26d2c3ab1961347e1d78cb09c8f0ea46584c3d8d7232c2706c3491961383e1ac8cb0992b0dfc6584e179c6a385a578ce3515e232c27b5cf6b0c5d3a8671a8ea09ed732c41d48c491ed618c462986329ed7)) (q (ReplayFast.packedGroup 3 0x30ac3158ad71c563d4c6ac86309647312432185f7164531266248e2d1ab232e458f8c531bf938b6615862a963f2e7c3188f53163e38b47158c2d16d632545f58e310baa2ccc1f38b2096472c8c3174b33966618ba616cc2d0c5d3d4e214862e95af2b5c3174e0d8c5e38347a94ec98c163b245b785cb17f530ae65c824d0c5e30ac5e8862916163adc6298e591cc618f459c8f9c96672ccc68f4dfd9bfa3b1a72cce591a3d2e7e5cf8d1e98a704c468f4d598282347a624c2ed1a3d3e1e17b8d1e9973054468f4bfb97f617aa590cbfb0bc92c8e5918b21197218c431984771f0d347e31a8dfd8c4637f468f864308de) (q (ReplayFast.packedGroup 1 0x3e1c2fb85f51c5a38347708c4d1d913e1e7c38c2b0c56314c65c8dfd173e3124706864315ae182c5918edc95af30ac3158ad71c563d4c6ac86309c5b) (ReplayFast.packedGroup 0 0x3198c490c86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x210000200000000110002000000000020020000000000000610200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x210000200000000110002000000000020020000000000000610200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x210000200000000110002000000000020020000000000000610200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 57, 58, 113, 125, 169, 184, 188, 225, 244, 249] 0x210000200000000110002000000000020020000000000000610200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

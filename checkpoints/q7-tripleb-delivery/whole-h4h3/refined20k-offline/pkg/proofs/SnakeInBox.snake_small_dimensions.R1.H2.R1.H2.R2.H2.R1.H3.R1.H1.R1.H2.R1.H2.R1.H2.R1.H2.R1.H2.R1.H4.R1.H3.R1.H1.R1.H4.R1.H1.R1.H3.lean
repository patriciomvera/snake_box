import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x117e2826c)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14ce92522)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14622c41803) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13f8ce)) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32849) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xda1742684b) (leaf 0x1736df2a0)) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13b846)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x15eeb656a)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224447889) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x14167b4f4)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x2b5)) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10d613266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 44 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 41 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1488e0)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13ae6e4da)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x181efc2a8)) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e895) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12f65727a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x165ec4586)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x117195) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x146685508)) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13583a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 39 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 36 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11be3026e)) (leaf 0x1822c456891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x150e9a28c)) (leaf 0x1ce39471863)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13866927e)) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21b435865) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x17aeee2a4)) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13c8c8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619431843) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1626bd578)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2644a893) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x144681286)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e891) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 45 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 38 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 50 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 42 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x13a844)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15aeae292)) (leaf 0x1f23a472869)) (.fork (leaf 0x10e18d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13de74282)) (leaf 0x1c234466891)) (.fork (leaf 0xde19c2782f) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1887092ac)) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13365f27c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c31827) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x16c6d129c)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x14968b514)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22a453889) (leaf 0x114e22442))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 40 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 37 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 53 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 43 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1378be)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1468dc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13766727e)) (leaf 0x1a232462889)) (.fork (leaf 0x1d21e434867) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1776e72a2)) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x12964b276)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c32863) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1616bb296)) (leaf 0x1da3946686d)) (.fork (leaf 0x1a224446889) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14267d4f8)) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2bd)) (leaf 0x1622b41882d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10e615266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 30 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 38 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 34 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 50 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 41 6 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(start h 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x121e3c272)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x157ea8290)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13be704de)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x1857032aa)) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13165b27a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1696cb29a)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x148689288)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d452825) (leaf 0x113e2043e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 47 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 39 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 36 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 43 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11de34270)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x15369f28e)) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x139e6c280)) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e6f52a6)) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12d653278)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x164ec2582)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x145683504)) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f899) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 31 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 46 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 39 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 58 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 35 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 51 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 42 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x125643484)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15deb4294)) (leaf 0x1d638c5586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13f677282)) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x18bf102ae)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2844f88f) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13466127c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x16fed829e)) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14be9051e)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128820))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 33 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 49 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 40 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 37 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 44 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x118e2a26c)) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x14d693524)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x136e6627e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433865) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1518f2)) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x128649276)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842c821) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x14b8e6)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x141e7c4f6)) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb035e))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x2b9)) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10de14266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 44 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 38 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 34 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 41 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1398c2)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x156ea6290)) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13b66f4dc)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1558fa)) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13065927a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x168eca29a)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2644b893) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1448d8)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 39 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x138840)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642a819) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1478de)) (leaf 0x1d6394718c3)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x140850)) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1538f6)) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12c651278)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x14c8e8)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x144e82502)) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x110619430))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 35 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 42 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x124e42274)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14a864)) (leaf 0x1d239454869)) (.fork (leaf 0x13e2444788b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13e675282)) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x15787e)) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x133e6027c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x14f86e)) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b22644b889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x149e8c516)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 33 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 40 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 37 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 43 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11ae2e26e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b819) (leaf 0x1da3ac728e3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x14fe9828c)) (leaf 0x1be36c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x137e6827e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1528f4)) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12a64d276)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xce19431823) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x161ebc576)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a625449883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x142e7e4fa)) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x63e)) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 30 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 38 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 41 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(finish h)⟩,(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x122e3e272)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x159eac292)) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44680d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1418d2)) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x15687c)) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x13e8cc)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14e86c)) (leaf 0x10ea1b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x148e8a288)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 48 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 53 0 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 43 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11ee36270)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1546a128e)) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744688b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a66d4d8)) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1548f8)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d88d) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13d84a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac33863) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1656c3584)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744a815) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x145e84506)) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x20238440861)) (.fork (leaf 0x14227c4c821) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 31 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 46 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 39 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 59 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x126645274)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15e6b5568)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x11018f) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x140e7a284)) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x18ff1862e)) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x134e6227c)) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x150870)) (leaf 0x87)) (.fork (leaf 0x13e2744d893) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14c691520)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 33 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 49 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 41 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 37 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 44 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11862926c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb215c2a819) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14d69328a)) (leaf 0x1ba3546689d)) (.fork (leaf 0x18622c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13666527e)) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219c32829) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x173ee02a0)) (leaf 0x5602c)) (.fork (leaf 0x1b62744d893) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13b8c6)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x14b866)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x141e7c284)) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x2b7)) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10d613424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 44 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 38 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 41 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(start h 3 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x139842)) (leaf 0x1762d459833)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1566a5290)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13b66f280)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1942682d) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x15587a)) (leaf 0x14620c11803)) (.fork (leaf 0x1422744681d) (leaf 0x132834))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12fe5827a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c61cc33863) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x14d86a)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x144858)) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 47 4 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 39 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x11c63126e)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x14785e)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1386694d0)) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x153876)) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12be50278)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x14c868)) (leaf 0x1ee3d479873)) (.fork (leaf 0x16a2744a893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x144e82286)) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1cc32855) (leaf 0x12681c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 38 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 35 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 42 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x13a8c4)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15b6af292)) (leaf 0x1d239464869)) (.fork (leaf 0x10f18d) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x13de744e6)) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x188f0a2ac)) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13365f4bc)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x16ced229c)) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13225c4a889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x149e8c288)) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 40 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 37 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 53 7 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 43 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11a62d26e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14f69728c)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1376674cc)) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433849) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x152874)) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x129e4c276)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431843) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x161ebc296)) (leaf 0x1da3945686d)) (.fork (leaf 0x1a228448889) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x142e7e284)) (leaf 0x1181d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x2bf)) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 30 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 45 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 38 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 34 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 50 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(start h 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12263d272)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x149862)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x141852)) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x185703604)) (leaf 0x15222414809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13e84c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1696cb594)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x148689510)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 52 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 43 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11e635270)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x153ea028e)) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2444688b) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a66d280)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x154878)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2744d895) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12de54278)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c31843) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1656c3298)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x145e84286)) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844f899) (leaf 0x11161b434))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 31 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 46 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 39 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 35 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 42 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x125e44274)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15e6b5294)) (leaf 0x1d632c5586b)) (.fork (leaf 0x10d18f) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1428d4)) (leaf 0x1b635469893)) (.fork (leaf 0x1021c434831) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x18c7112ae)) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1346614c0)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1706d929e)) (leaf 0x7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14c69128a)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 33 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 49 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 37 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 44 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13783e)) (leaf 0x17a2b45582d)) (.fork (leaf 0xc21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x14685c)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18628c41803) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x136e664ca)) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x176ee62a2)) (leaf 0x5a034)) (.fork (leaf 0x17627c4d893) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x128e4a276)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10218428821) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x160eba296)) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x14267d284)) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x2bb)) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10de14426))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 38 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 34 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 50 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 41 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12163b272)) (leaf 0x1762dc59893)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1576a7290)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13be70280)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x184f022aa)) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x130e5a27a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x168eca592)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x147e88288)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 47 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 39 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 43 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1388c0)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x152e9e28e)) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1408d0)) (leaf 0x1d63346588b)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17def42a6)) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12ce52278)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619431823) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x164ec2298)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x145683286)) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 46 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 58 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 35 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 42 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x125643274)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15d6b3294)) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13ee76282)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1578fe)) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x133e604be)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x14f8ee)) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x14585a)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d22e454889) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 40 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 37 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11b62f26e)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x15069928c)) (leaf 0x1d639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x137e684ce)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a6ed2a4)) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13c848)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac32863) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1626bd296)) (leaf 0x2023c4688b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1438d6)) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 45 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 38 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 50 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12363f272)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a6ad292)) (leaf 0x1e23a472869)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13d673282)) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1568fc)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x132e5e27c)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14e8ec)) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14968b288)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce2dc53827) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 32 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 40 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 37 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 53 1 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 43 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11f637270)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x148860)) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744688b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13ae6e280)) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b42682d) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x1816fb2a8)) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13d8ca)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x165ec4298)) (leaf 0x1ea3945a875)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x146685286)) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c48821) (leaf 0x111e1c436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 31 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 39 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x126e46274)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15eeb6294)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14167b284)) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2b3)) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x134e624c2)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1508f0)) (leaf 0x4e01c)) (.fork (leaf 0x17627c4e89b) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14ce9228a)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x11762744c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 33 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 41 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 37 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 44 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd61e88a6896e70ec42bf4b7180c6019c5314b6f84ce09945314b6d8b1a2cdc0cc4b6b895e12d45344b6992a614b44aa4b6789be138c5344b6581562c2a5b1c58f02ae0a045b0c27d0b8609da596c1b716592d7e20984110b392c562638b1496bb123c5324b5b870213c25acc4db09b229a25abc5c101bd2d5624884a096a7064c2c64b518f061e62599c24916652d3e166859a969b04642c44b1d8b0a2c742e18b0694970ac40ca4a47948e292c1e34b4b92fa29fc4bf4b4991c608144724b47836e0b125a2c3710b012d0e45c88ca9683247c53e89209677265c59d4b3f84b20afa59ec5db058d2a0654089a096772a044cf4b398a5614a42ce4b378486163259ac49309412cce16982c896630e6c1d083c6965f0df41a74b2d85a60b0a595c2f716492ca62c282af160d2c9e4a9828512a92a064cd8a8113392c865908580964b13f41c0850d092613a2591c581073e0e941e34b21878217cc1e14b1b963615fa58fc38307552c76071858496370eac2f983a89633046c2c44b17822e162258ac4c514c92c4e0cb858c962304842c44b0f85861642586c17102d6298a57fc17515fd2c2e09085cb02352c2610181ff14cd2c1e06e8584960b09241654b03875e15fa580c3b30afd2bfe0b98a6295fb0afc57dc1cd0396298a57cc2d508612bde0e081bd14c52bd62bf8233009e01da579c1c50386298a578c19d0346299a577c9bd13992ab6556882e95db2ab44164aeb955a20aa574caad10512b9e5568826953f2a7c3a24ae5953e1d0a571ca9f0e812b8654f873e95bf2a7c39e4a9395261cda56eca930e692b6e549873295b32a4c3984ad795261cba54bca970e312b5654b871695a72a5c38a4ad1952e1c4a567ca970e212b36555870895972a5435c4ac9952a1ada563ca950d692b1654a86b295872a8434b4a9b95361a1a560ca9b0d092a7654e867895232a7433b4aa78cd22a9c548865a957f2a9c32b4abd8af20d7a55dc57d06712ae62be8336956f15e41974ab58b1a0aac559c15f031d2ac6536835509760d3a557c841108605842c64aad904629c44124a31888e1124225844d14d212c4259859c951b03642c24a878d1e1a44544c35d0b0d2a5e3868a6f0e1d2a4e395872d151f161404f83ef0b1d2a2e38d85bf0e392a663a38749017a161254fc73914ee1cea552c6fb0df21b4c2dd86d495572aac37486f695572aac5528a950d762a8c3568a9f0d3a2a6c3468a9915162a3c5498a9715122a1c4e589c90c392a1e543862a95132a2431c4a97952e190a549ca930ca12a3e547866095172a2c3384a99953219fa552ca9515462a8454d8a9d0d9e1b4435f86b90d521aac35086990d0e19e45528a91151a196432d86550c9228c43234aa58cd22a943324aab952a2a8c55086e50dce1b4c36a8aa90d961ae435586970d1e16cc3484aa98daa1b4c35e85b90d7d2a9e553864514d6191a553ca8d0c912a961dd8580952b1abc53a86b095472a8454f869a95432a845518a9515222a34335866d0cca196432d86550c9228bc3234aa3953a19ea550ca9b0d112a7e54f8a9d153219f254fca9b0d152a763398a730ce92a6e3408a6d0d052a665458a950cdd2a2e5478a8b0cbd2a3e5498a8f0c9d2a4e54b8a930c812a5e54b8a991392271c30d4a99950e18a254bca890c6d2a565458a910cb92a2e5478a8b0c992a3e5498a8f0c7d2a4e5498a95138e271430c4a95950e189a549ca890c692a465458a8d0c952a2e5478a8b0c792a3e5478a91138a270c30b4a91950e1892547ca890c652a36545863b151a2a3c4e089bf0c252a3e5438620951b2a243174a8b95162a344e189c10c292a365438622951718c4544c57b0c592a1e2bb861e950b00242f3800a950700242f2800a950300242f1800a94ff00242f0800a94fb00242ee800a94f700242e7800a94f300142d6800694ef00142d5800694eb00142d4800694e700142d3800694e300042d2800294df00042d1800294db00042d0800294d700042cf800294d315f42bc859894cf15ec2bb859694cb15e42be859494c715dc2bd859294c315d40054a5f8ae6002a52ec56b0015296e2a7800a94b3122c0034a578912001a52ac3f7000d294e1fa800694a30fcc0034a4f87e2001a526c379000d292e1bb800694930dd40034a4786e6001a522c34d0005290e1a5800694830d240034a3f868e001a51ec345000d28ee1a1800694730d040034a37867e001a51ac317000528ce18a800294630c4c0014a2f8622000a516c007061e0012515c007061a0012514c00706160012513c00706120012512c003060e0002511c003060a0002510c0030606000250fc0030602000250ec00305fe000250dc2e70011286615d8008942f0ae40044a15848e0022509c245001128460b48004941f059c0024a0d82ca0012505c163000928260538004940f02940024a0581460012501c0a100092806049800093ff024400049fd811e00024fdc061000927e602f800493ef017400249f580b600124f9c059000927c602b800493df012400049ed808e00024f5c045000127a6021800093cf00fc00249e5807a00124f1c03b00092786002801f000d277e002801d000d2776002801b000d276e0028019000d27660028017000d275e00080150005275600080130005274e000801100052746000800f0005273e000800d0005) (ReplayFast.packedGroup 6 0x31de63b8778953b31dc3bb4b9f98ee2e7c3bd4ae195c21d7a63bcc77153a2b9456e8ad315aa1c9a63bcae10ec531d6570876095df269c5774a8193322a025c9c98917252f264c38bc8969725ac5a54c7392d22d2a55fc967157d2e5e4b28abe952324445484ac1921e2b025a0c90d16822e5c48c4b4196822492638c8e718df2344636c8bd18d722bc634c8991777220c557cb9910dd2b4641f8ad095b320f456c4adb90762b6a5cdc83715c52e665738b99173620d4557884497372e6c4294b9997322182556c80515592bb64018aec95d720045754a7b8ffa2ba2573cc6715ce29ec3fd8bbb101529ee53d881898cf1f94632c7d118c71eec630c7a718bf1e5c5cec781159f1db456bca990eb12b7e37f8b8c95332e5454c8adf15ae1c7c37e8ace95332a643a54b958dd62b0e36086d6958b19545624b918ca62b12577caef17222b0c4d94b91972226ea577caef172a2b0c4d84b95972226e25a5cb4b12f62e544b94b4b9696260a55fcabf12f22e544b84abf96962602548ca91172e2472548cb4112512b065608b9712352b065a08926950f2a1c5cb8916950f2d044914ad195a22a1c557884c950f2e6c42d4ad1973221a256ccad915a22abc4254ad19736216256ccb9910cd2b6e56d8ad9155e212256ccb9b10ad2b6e5cc886495c72b8c56d8aaf108d2b6e5cd885495c72e644314aad955a2b8c5dd881295c729ec4104aed95da2b8c5dd881095c729ec40f4aeb95d62b8c5dd880e95c729ec40e4ae995d22b8c5dd880c95c729ec40d4ae195c22b8c569872315b52b8654c874e971b2e345708ad915a21c825c6ca990e992b165628b8d150e2b045488abf173931761f4858698b70ca454d857e97130974288858e95fb164416f8afc9767163c16f8bb294e329c45c44a6f94de093404b8094965b16440db82d3165a172c1644c59965a164262bca6d009e06e40254c5594de02dc04d8094965f29b45974b3196621602629c39508422ac24fcc9f913e207ca628c9f313f607ca627c4e70bee13ba626c5910592172c1614a47948e1602625c2bf0b2131261648590988f09cc2c74c45886a161a621c4330b0d3106206858294ff29fc2a84c3f94f21232541ca8305f530f603d857e98770eac2bf4c39875215fa61bc3ad0afd30d622d85889867115c2c44c3194ea0dea617ca71027d30b6254858a9857129c2c54c2994ee0fe2613ca6d0095309603a857e984701fc2bf4c2180ee15fa60fc0790afd307603e857e983706242c54c1994d6008260bc0df0b0930560c3858a982709d42c74c1184fa163a607c27b0b1d303613c858e9817036c2c24c09819e160a603c0cd0b0530165398040980703242c14c01832216325ffc18d0b152ff6205858297f710242c14bf98942162a5fbca830ae12fd6252858a97e706642c64bf1831e16325f7c4310b0d2fb62aa859097d70b042c84be9823a16225f3c11f0b112c2e585858897cb0f1c2c04be394da0d3a5f0c3cb0b012f7e1e0858097bb0f242c04bdb878a16025ecc4590b112e8622a8588950b2a1417e4a9b806200bc2c5832d0b052b4e5698a9b0e061c1455285810dd21bb436c8ba117af1af41c986be95371ba454d4b5991c62d644724bd58196160a5e9c17902fe298a5e8c58f05c6163c04e8aa0979f139430284ea979b094c5314bcb89ba13842ce4b9d973a199a54dca9b0de12e4e5c9899097932e4c4c74a87950e1a4a5c6cb8d0d452f162c3835917892f1e251858a978b161c2258434978725d42a68976978322540d28896977f1f3422787ce977b14242c04bbb90122e944034bb98fb21f342e687ce976f062c2c54bb5871e11525d9c15f04f92ec60708584975f11dc2c04bad855e02bc1474bab892e0c842504ba987f60ffc5324ba78ada0cc25d2c47b0b012d362c4812916992e8e2c4812902322a9e081810114c52b361b783c0955306542c64a958802100c5324aa384ee163a550c2b116f52aae53583189593161c21c85fb08692b2e1f68449087d2a5e25d84b914c92a4e10081fd0b352a7e44a81b1112d2a2e274860709c92e7e5cf8a8b153e2a4c56a8729152e2b2c5648aab15422a8c54a87090e162aa456686bf0d7a1bec37c868f0d2201c41cc857e959b1a5c3558acd0d7e1bec35083b70b012b3635c86a70d6e1b3437086e90de52b2656486c7159a2a9436e4acb959a2a9456586e10dea2aac3854a8b95321d4a5cfc7670eca2e7c3aa8a8b0ead2e7e56a872515ba2b9454eca990ea12b5656a8a9d15361bd45cf8acb0dc52a763838a9b0dd21bc254dcb9f0dbe1b745548ba1958e1b0a5cfcac715921b22563cac7173e2e8454d8a9d173a2a9a5d0ca870d292e7e5c686a4973b16342c286650072198a53dc81514f6205a5cdc84f14f221425ccc85d093a217a5cbc913166e24525cacb9512de15244b64b958b162e544b6854b12dd2e562c1896d054e25ba5c9c98d16ee262a561c9ad150626ba5c8c9b5150a26da565cac90d9a2b2c5c68aa30d512b265648b91150e2b0a5c8cb8d0d4d2a1e3478691150e014c2bf4a998e8e2a642c484050e912e3e04c80e501c12e3634f8b450d412e2e2c5849509fa0c7c2504b8982b205e409f4b8796ee154c1644b85886e161a5c1c3e7086d2e064a9828712a92dfe217858696fb0b142c84b7b82be09ca5bcc5150a2e29925bbc55f0b0d)) (q (ReplayFast.packedGroup 6 0x2e743e14c7b98f231ea639cbc318e52d2e5e18b4a957f2f0c55f4b9797862e5a64ccac51931325e5628c96958334445604a919a2224145484d89958a24ba6c3cac51261361605b80b914c5360e05f80c114c5360659b85090b1a057c0f74d7f8b0e105c564c44b159135f660e85af187935ee37d83d70df135e645d8b49171935de09c8be69aeb256c4ae8b69128a25226b9c46917f535c64a98c5112a935be6898cf70ed62b5a6b6cca7045213b26b5c19f0342166a6b4caf102aa2fca555c33506362aaa5d8c585027202745d84d679782222443588749acb227c4508bc110d6319a6b1ca8117922cec6af4d61887a17f421d4d39883a161a693c44b06ce10fa5cfc52d051a163a6aec23f036607ba5c8cb3717e131e667b8c7917221da462d8d5d173d2e4654e8b9e98b734743aa4ac5999e24aa67bc71b18ba1c725e1cbc30b1e33dc2c24d139a262b1462d8b909a27160c6898ac51a4e15fc1958b909a27162c5c88033158934066808d130b15344648489071a2234e42bf4d5f93562bba6aecae118ed27c61c4836917c527ce4f989f11879356e2c7815f0556311a611c12d1a1e2fba6a5c0b51a952a86550858e9667164416f8b3298a314d42998a68949716340af8a4a93f327e46288c229ab32d141b781f29aaf2cdc28481f89aab089c1114d5382be08fc0fc4d5187120e345324d4f83be077461e4d4d8b0629945d483e1147d352e0118c189a93329c11384ec94732f9451c8bde99d315fc1e8832319d2351e2f68c369a8b0f4c1ea859c99d333a42bf4b85970a17b455e4d43855a0a3a597c369165d35062bf8469064e2c6a55ec58708922af25c2c58708920f945c24d3f829234ea52bcbc714ae2fe269ec32b064e306405a85829a77056c6174d398a0a08d42c54d37804e3062613c055184d34d61ed83d90b3934ce5478c1699ff22d446488db19fd34c60d38a669a5f1df407d877e9a5b1dac6384d2b8b0e112c1ac8c44971b230c552c8d711d931162c38c430bf2311256acad5154a2e32694c0511959343e0948d0f0b0d349e5c88a9b1589349644f8d2390ea2222690c77d081e1dfa68fc9530a6a25524f1cc3d13c6308268ec77d01da1dfa607c8e3041a239266ac58314ce32b40148cd49547163c55185d5181d346e49c89489a331e943d64b6791c62d9c4724d1782fa05dc5314b198b1204a40558b189a2b163c4a28b271936252c4ad8cf49a2720c424388329a23241c11c890899ff324c6528c9511fe325c5608cfe9a0b111c6824d079a0e163a687c3e70b0534360948583025a2e0c2c34d0b8df61be40418d098112299a683c15d16c129465288b849a0b11342ce4d0391b623ba613c04d184d3406418814f106532fe01b8cbe947f2fec51f8bfc99ff326c4988cf519fb24ec67dc94b12b533e61098a6699ef25d4159897699eb31cc5cb8a8117922b9459d8ad299e7112c5344cf1889630c2677c13b0b352fa60be8177154d2c5e2c48b170b8e2fa2676c58b0a8233ae2428a4197f229046164ce986460f445b94ce785322eb2672c36b17c5338e154828e99c315fc28183270afe0d6c2348c3a99bf16240938135161529365f78a4d17093376032806914c5330e6618bb099b70f9429a852699b32d145ef4cd78afe00a40448c1e94bb29742ce4cd58b06301c2de8c0899a70234045859a99a30c845554ccf8a361644666c2630a32163a55ec3e51885331e6638abc999711841fe845c999303bc07a8b08998f014c544ca890afd33165d2813918692d5e2c28b57160d2f361288bcc998704dc09e859a998305146174cbf804601a40568c1893ff05746174b3396661642500ca0113fe312a65ec271182d32ee23b845c997305246174cb788e6117c61a4cb581ca03a45844cb3815602c45d04cb1825204cc61a4caf84c2097c5314c03980617145ea4cad81ca03a45334c1b8b1605341518c1a995704e409480ab02452d865b0858e99530e1c5f14ca7846a13fc2c54ca5969223ba651c57f184616c460f4b938afe020c0288c3c958724dc4a34a87925a242c5434a99917e2362567c8bf11a5317e44d88b098cb2e644424c6790e222125cdc871111529ee53d8b9a95cf1f4c3f34ae38fa61fb2574cb9d0f792eee3d487bc98d71ea43e14ad795ae1e6256fcadf0ee931b63ad877498df2b7c3b74c718eb61dba634cc6918e223e2634cc6918de23aa634cc6918da2352634cc6918d62302634caaf18d222ca557caaf17762272557cb99155e221a5cccb9915d22b8c573883897332e644394ae998c62ba463387fe98c7318c63287e898c7318463187d498c32e7463087be973b2e7462f87aa973b2b5c5ce879a95af2b5c567878495af2b7c56b877095bf2b7c54c875c972b11f41b04ac78ade0cf256acad5158d2e3656a86ed171a2e543804adf95aa2b7c56186ee96972d2c5c94c7398e62e4a650c95112c1327e4a78960993b25444af4c9b929e257a64cc9331281325e499893e992b240c5484c9391c223d2648c8e111e5323e46f88f2991b22e44664c8b9122229a644c893114d321e44988a8990b2b4443e4aad8fe62ab2641c7f5155932063e587dc98ff1f243ee4c7d8f961f7a63dc7a10f692e7e5cf879098f32e7c3c74ac78dda2b7a56acad5158e1b1256ac6c10db52bbe4d28aee95a7268c5774add934a26a2572c9a31351) (ReplayFast.packedGroup 6 0x333c2c680670222045462a851315f9315662a89fd1601315662a85849603144c2878591199a1612503cbbb15c72b8c5754a0f8b16299c578814117fd279e23b8ccb882e332a4fdc9fb13ce283a542c241150928265048a07181130562c582a31829297652e858f132615a44ca4a5d93260b944ca4bb98f8e2ee2664ccc914ba2a4a581cb030bd22c02528ca5514a1394e3c98d390f29391e4778e469ca336d44a54ae795ce29ea727c1f70b6a07e267fccff17af2f5c2c04b4785c22d1a726c4f51c972a5c6274e499b122232723cdf119f93916248849714c9390e0e881f89c8337ac11f8e2897b7334c5ed4d9b8b1e32bc0af8d9a9c7f32bc62a4e3d93ce38b271dcaeb0fae1faa71cc1ef0bb207c271bcd791bc52bae70e8aea950f38745434a7b9c3a29ea576ce1d15d9320e70e8c82955b38745564c659c3a3192557ce1d155d38d610c821b03dd38ce5338b090296079a694c1e903ca052c6944e31859a0b446894a038b1e057c5d98a03188d38be1688a829c5b15fc0148ca29c572cdc6ab8a0f13eb07e44fa81ee9c5308940d982229c4f00dc69e4e2586fe118c22e4d198fb22ee45df8d189c4736bc5cf8a669c431df420a877e9c3f24d449c4d9f973e367a5fec895112e2a7c6984c41988217ac5fe4d9f9b5e367a608ca0318212b6e56d8c7096d722545b588969b6f08ec6db4e1d8ff2383c3fb4c7798ee1dac3b94e1b915a06ec4554e139c26163270cc60b0a4d385e1ee83df14d128361b78a389423284450681e695a305446174c6980a230944fd81e699ef0e1c1c58a649a2703ac073859a99331d5c63685830f0e1e2468e876918e1297607880f9161131f623b8ba0999b163c16f8ccd154132066408c7d0f9a1f3c3e285cd0f7129865308a5c95b716043748bd715a9361e5218a3b17b9330e2c2820103fa32d46614a919522361a64bca91192d2bae5758ada953b2a743c54c7798ee1e326c3cd87193134066c3893c96832d0447488fc950f2a1c6808d1319ee31a256ccad91a022b4443f4e1595b221ea6c4cad910f12d065a08d88958324045604deb80da37aa709c2b70b0938461c985809c1f383c2c3846f026615fa707c58308da161a706c3910b0132e621183fd08c232ea6f7c9d71bdd288e5118b78979b2f4c5318bcd197134fe0bb81bd1a7d37e62818df89a1f04a40968d0f17f52e165c285869c17092c69f4cb7996e1622654c42106aa32a25d5cbab0b1537ce0bc8df29b87097c6e14d9582e6096c6ca4ce5898633926dec95312aa2e046de4e0984a206d40a48a709a97019c6a54e0788360d441b28be298db31d46364e05974a11dc5854e0389f20e042754e018366354a6f3c41b1bcd37fe24d849914c937f62a28a569bf712142a08bf897db158c5f64df986b637e2615c323185537e6242855d09a137de12c858e9beb12142c54df384b634ea6f8c8ff1581306601b8c189bdf32bc69d4ded8b1615141938bf89bd701bc5314d918b060c746c84de9983a16dc6124bef84aa095c5314b7f8b0e2dfc5f74c238b0e11b41f38b7f1845379e1aa8dc4992b325464b4dd996d2163a6edcddb1bb2166a6c7cd8f0b0937964768de39b1223ec5a04c3388ce30ca6f0c52f12a9377e3be80fd0efd35d6213842514c927864f089df1a1615fc6bd85809abf24d449c894d194231cc5408d5f16762f246ba8b969bbb15645fb4c3397b218046194dd9912a376444b4ddb912e22540d5858c9bb306bc2c64dd789322a525aec49516b936ce2c280bb1b6537566e38a65093213926e9c38306a6106c6e24dd1816602d45314d7d9afa15fa5bfc5fd16fd283e5078a669b9f1ee45df87c10fad35ce2c183271ae533f65cb8d8719f937364ad8b96971f2e3c2c24dcb89de17d42724dc98b0e11246224dc7897e130c5324dc589860db45f14dc3838637060a2816b1a7536fe1c78dbe97731f6c5dc87b90f8136fe2608509179d2aa62c68aa90ba62d4a65cc159036a32e261bc57f08d230da6dec2890b3530de2bf84fd064e30da6ddc5830252301a6dcc9e513ce30926dbc22f0b3536d66c3893a9b670abc5464db18ba207926d7c28b0a5a163a6d6c397072a29926d5cca709ea07926d4cc5d0a4d369e0fa85d303e536960a784870b15368e0f485b103c529f653e859c9b4311dc21d4c3b88c60d6c61d4a8980a62a226cfcc5114e6299a6ceca730416299a6cdc09b188d28161c284fd09cd29662c584850a8230b46768a5914d133961c48ce493ef30844fb8c1e99c70a446714d55836601ac11f8d5496eb0f3c5ba4bd597aa28146034d998b022f6c2f78bdc9b2f13f42744d95836a05746604d939422299a6c8c58307ce150c5fd4d8f8072163267fc6e915a92b161c784e499eb161404c80e5182d2f0e5e1894d194235d467a4d119786344456288a5116e227c67f4ae199ee1dac2c285830eae347457087730f0d34565e18d149b1b2f0c67a4c959a223252543cac51a222a1a5a0cd11168131d667b8c7494f7340453d4b9999ee34046898b9911152b6e6808ada95b3340456c4c859a02321254eccf71539362e67b8ae095bf344c67b8ade98ef33dc63b4c659a2633dc6808c6495d333dc6898ae898c333dc6898c60955f344c67b8d01155e22c2637cd1319ee31ba631ccf71a26318a56bccf71a262b5a56accf71a262b525ceccf71a26))) (q (q (ReplayFast.packedGroup 6 0x3a3e67f8c750ee639e43d78b9d1d1e161a6b1cb971ac52b8e6308ae29db3105c4f38cb30b0534be3be877f0b0a34bc76c4b5b89fa13045ad4d5f928a357c2c74ddd89ee3772511ca2314c93b8668284ad14612fc62c585471be930e62bf8503064e30e2698c1b11a61282e27a8b5d189d2d4e5a98a0b17e1317e5d28c5e9dbf3b7c2c04ea388ee3a8a76fc587071e279a76ec38f13cd336666c8c569d87071c7614d459686323a677c13519dd33ae675858a94b7296c6a24edb806a06b40cd4bed8b2210a45f64ed981e6299a76bc03516a53b5614482870b35379e1ca8de69da714241c78bce98bf2a3c5464d2d9a5a316c73c4a038b1e0b7c5014de19bc2254a5d5cbab16f132366468c5e95572aac5324ed1810e30126adc58f05be356a4eacb37055e163c4ea8ab49d9f0b745424e2b9b1e2f7a4eac58f006e00d416f815f13aa280c5b68afb1c553b3614e8bac9a5b31b46968e56959b11dc5664ecb8b1e0b7c4ea4aa38b1e02641418aa29d9300d40d18aa895a71e8c3d68ad30b0d3b1e3eb8aec93bb0dfc73d49d993b627644ee8cd49d8b228c72a4bf995ce2efc2c34ae98b0e2ba45df8ae6963316240358b189ce739cc2c14df59bea2fe2761c177185d29e653c8cf294eb2ff453a8b6a9d8327a46104dcf8f5a373a633cde318ce23b462f8a989d0316344408bc11d012bbe1b3844495032a045774b0188c62c02729c38f1ca53a1664b88d719363a12571cbbf15c53afe5768c82958323b45604b9997322b0275ece1511193a367468b6a967704c47174b6f96de2cea529ca5314d13aee2f8844495a731ac7474ae595ca2b4a644c58d11022f046444eb99b9e399270bc6fb1c2e1be25f5c5df17d53ade50a859a9d6b2b546384eb391463962756c1c91d5935de2c480ab1aed3ac66798c429d5f1bec66986f89d0b36344768e8512b5389620b8e249d5b0b7c6254eab90d6396a754c8dd11dd396e5cd8e5b191b22046334ad98a120e3c2754e4791ba391a6e8cdd11615366e4ad8d9f92a6367c4aa4e619b862bd45314d5f9a02357c4a58b2712b632847304c2987ca30a2685cd0b127134a61198d2893ab27544e88d9a98d331a42bf4e3f8202275471f4c8399062b62556caad15b132166418c8495bb2ab46424a8195022b72572ca8115c9395672a8c8c9d4f39544644e599caa231a54eca9d1cb131de63b8e5895db1fc45764e578f12395a752c2e50ad2163a720c16d1c8138ae2848e2a99ef33dc2c44cbb9a7232ea5dacbb50b1139ee73d8588968f2d1c2c84a239442288a749ce930b1127c625d89f095070bac5414b2f86a62cba581cb030afd34fe1258d3e9577363c55d4ab99b1e2ae2685cde3153223b2745c6fb0df23a2c6854da186de3682751c41708b93a863eb8ae2987730ec2bf4e9f89ea3a7628484ea9ca714247294cfb993633ea5a8cb5118d52d6e249850916b53a6e2848d5109d53a660b58c2e954b2a945604e959d2a39da74bc6d5155d2b865708e569933326472b4e5b9142396a74ac40316f13a4e1bf84771cf52a1e17b8a869d230e546ff4e8f977e1f5a52ec5850ed634745574b8d91de22246f8889f15222e3452e4a7b82be29ea590c1f91ab22cdc5904a8385420b3c1158131150531f60838ba099ef105c67b8c7c99530da46544e8d94ee2ff2745ca791c2d2e3672d8b8d1bc527ae4f58c20976b11dc5da4e899a02252a543c23f02da2a1a743c86d0b1616344408bc11c3d3a164a58ac11b6939c63ab85830b0a1dac68e8e709d0716245b88b4c9d03222473a4e7f89ea124c2734e7d8fde2bb2711c9531c46255273dc41708c630d273cc7871cad39de306853c9bdf2c346f74d9d9b3a37924f8c35513e137be57d8def14c539d644f8e5a9ce700b46dd4e7198e22d42737ca9b005a2fe24f8c41b13e139b664a8e6b9be2397a734cb510f5d399e5a88bba9a2321dc4444aeb913e396c4614d659aca396a644c8cf0f8a34643f78aed1b121f043eb8c89111a1fac4518aeb1caa21d464688891a21398e6da89851cc539963f58aea9b2707e44fa8d929cc7252c4ad8e61972e358a617c159185d29ee4fa8af09a4b349472d4c6398c629ea72fcc9b1b6a33ee67d8d8c9cbb0c8c5e349fd92a627f44aa4b99918a235c5a488ec96772cec5314a87839208a403582229ca713d424984f097af2f044354e1f98ce317a5fbc46b17ed345620c841b14c92dfe1f38b7e9a4b22042c6858b10da2f0469249ff8b220b7c4ff8b67954e312a6b2c8810b1a21dc4448d649b3b238c4728c0f1b3a2d9a5e1ca7514d12f9e5f3858898cb319462f4be7824a04d45f34b2f88362cba59dcafb14e12f265e48b3a9c0712dc2848e0294bb29746808bc31a2a387a70dce1b17ae394c5434d5f94ba357a688ce1b14ba34426b7ce5317ae35ba6c6ca5d1b19317e70d8c5e9c3b394c5eb8e1d1731323670d8c8c9687386c5a14adf97ae2b7a632cbd71ca63192574cbd71ca62ba2630cbd71ca63182637cbd718dd318e5eb8e5318c52b5e5eb8e5315ad2b565eb8ad496a3394c5a84b9d9ca62f5c5ce4c7b9ca631ea63cce5318f21e843db4a8194ba2a0259dca5d1675396e70d88b49cb3394c3cf4e579ca61e7272ace1b116d33ce2248cf296030e1422e4aaf9ca6386c5eb8881155d358e52e8b4b1ac527f67118a7518a136a63068da898ab) (ReplayFast.packedGroup 6 0x15fa5aacb550b152f865d28b4517c1351e6a3857e9c5f08c47174d199a3233fc63a8c7719323cec7388f3f15a63afa68ccedd0b0134b62848dc709e12ab66e38ed297f31f843b58a9d0f722fe467f8aad1a5a3462502c49314093d162c6816d15653cbe6408f2e9e8739f45564f2f9e5e2ab268ccd191cf93d0656a8c749e7f1ecc3d78bb89e331ee45df8f189e53100c7944f3d82b22e4279dcc790f66320268cc7b30f8a3462660c1b519813ce62c489dd88ee27725fcc7b918f231fc6408bbf0f4a1ec266ecd3f19b929be04d8a6e98c331845fc4a5589fa0e147844c419882160a62fc585174a2a3c62f4a4f949e29542224f37919e35e25bdc2df16f52d9e5b385909afb15fc66e8d7c9647105c22f8b229b5f254c4aa85331b5e34842c18f359a3a1612799c2b115652a362bf8d47146e2f726bac499093616246eb8d750b012e865318027183130ce2c483fd1865356e108820f1a2535d62c48d7517693c060b780bb1e0130ce2c48385186537de6fb8d5a96e70be46aa4d479a8e2dca706ce0d16622e825c1c58708d22e0a73bce13055a39da605cc0b15192f5e440858d190e322c5eb8d889e632dc44e9ca6317a6008c4e94ab38b1a08fc5594dfb9bf6162a797cee71cf92d562a0847f16a93cb63d18c609e570ad47674f0b9e16160a53bca7719f138be09582ed054a38ba794c9f109f2392a643cc8711022232503c6e915aa32647388a069e4f1e8c7734c7199fe31c2792c09d1ad139964fc8a669b9f16243f18dcf1cc93c8e3b98e7895db39f45768dcf0fc1281e2c387a315a6399450380ff0fc1368e5498da29e4312f40e48c4e9e3f03fc6bb4b2196421602716ca93161204bc0428e2c9bfb162c1938dfc9e3b162423b8c349d97163c1588eca965b164416f824916593c6e2c68a8b02be355a78cc7c50fb13c5e2c882df036e313257bc4931e113ac62c384810a423ac2599c591036e2cca589c58d162630047098af6946708f40fe8e4e964711c422e4d219c423482788c35b07692cc66678b309e2b2a2c27c849b152e13aa57bc49d02de39da59fcb3f0b212cc608a81110a1e144c2c78ad98b220b7c59e4cc182b23302785c02b01d2301a6b4cd690b093c3e2c68f0f18aa15fc785858106de11dc7878113021638342848acd1b1e2b645988f0f199e01bc6f58af71e2a3c42598cb3108ba2c8c5198f109e2b2d6c2c54f138a723892788cf0f0b2204540888ccf05be2cf25fdcbfb0b053c3e287858e9e1b374c54a8b009e17105c2c34ad98b0a026c6b4c2b115192bde57b8dc0966316042018b309b67363c5478db29daf163457882b11dae35a25ffc19d17fd2cc6284845108a610046ea8dc706d633945988ad89e1313a430484e69def124c2a08ef69e0f100c6ea4f058a2616426d8cb091b6135ce2a383e71ae5281658a8a04960b0b4c5824f03810601446124c1b8b1608cc0168c1a9e030a5c157828e9467130474e4ea38b0a03a477c4ec382923b0a5fdc32717f530ee2bf84f908c630ec75189f1146610047254d5f863e37ea6f1cdf11bc62a446af4eff94ce32b40148dba9ddb3bb46034c398f4631ac67f8e7097ff052c5ff4b5d9aa22d742744c2f8b1e0aac12c8bb297df2fbc5318afb028e30ba582c2df16092cfe16f8b3e99c315fc670846906b617cc61c4bf186422fc2697c067004a274a5e1c58106de142423b838f17c934866908bc31a5d3ade1788ece9b9f03fc2c387a31b9d285e50b8eb69c7f160c0558e729b1b2d645398cf8940f1ee45df8a069a870e3c2c04aff853a2bfc6a14d7f8b0e0d5c6bf4a9b97a62eb26fac58b09ea37d260ec57f187a307454d8d0e9ad335a45334ef5918623746498c9519363bd46c64d858a2616425f5c59117d62df270bca8f013a10ea55ac35106c62f8a6a1c0af1a853bee77d8ab4945b28b45158e170b012a7654e877d18ee362c3ab87550b921dfa747c1bb09912ade2bf8a9b156d3b6623b8ed899a32d746684ae395c6161a56bcad71d1d274e4e98d849de72b5c7794bab8c1a2eaa566cacd0b013b360b78ecc9d933b242c64b3b846e2cea756cead0b21389623b8e24967b164459e8c4a97b32f642c44c27839a040c0318c269d773aec2214a71839629c265fc17d197d27464e88e3e99f333e44714bb18b0a02ac5d84c039806160a5c3cea5170d29de53b8b5897e7163453d815f17e53bf651c8a6894a328fc5284cf991ca303c67c4efb82f6163277cc035160d2b460a18ad09ca712dc72949dd93ba16225eccbd90bfe2e8277bc6110a79317e62f8c0b8b8a302a5e7cb37047e2f3a5f6c5910982183c5f64ab58b1a08fc55a4ef592b6252c6da8df1188f2d244774c119822311a674c57f09fa33a2779ce8f1cc93bc64f18b089ddf07fc0a98d569673167459c853117653bb665a8d289afb013c6be4a51949a29445344eeb8bae300259ac58b0a822cd2518c59105be32bc6264ee19dc212ac5184a7184ca29c2774c57f00a208b40408c249ba315fc11989f6962f16245b88b1702063742725cdff1c952d962c4812916c930665318b0d1b0b361460c4dab8926365c274857f00a236aa6d8cdb103c534b663a85850ed61dcc6964ee78f5a1f1c68c4d978926365a6e8c589025237425bfc58708d22dfa74ec3811d39390e0e78e4299a329946a88cd09dcb08fc771c15f13e9)) (q (ReplayFast.packedGroup 6 0xb7c0db85131cd52a7e65d8bb518fa144c29e846501fe384c5478a9f1b423aec2b2842d1dc233945bc8a2f066a3ac45fa4a9f9a7215fc658858f05be06dc735cb491ed2233c46d88ef1b122d0c648858f0b1a0ac467a88810afe26145998935192e39ac54f89ef171a089c47b49ef8b1e163415888810afe03a40148a9f182e27bc5c68ab311ed39ae2c7815f128a2c246ab8d531ab228e447b89fd1cd5397e6f889851cbd3cb64c28f2d1bc62b9c7558f3698d3332c2bf858d0b020e3c2c78dc3046600b469c8477196227bc6348df5117622046658d8f0afe34642c68bc119162d0c2c0838f1972281c3ab8cff18ea35f47938aed1d7a359c01682331a7211dc65889ef1db2163c78589630562251451a840119ea2f547a28513130a371c284857f071e163447b8aad1baa349460d8ab5126a3bd45068d7098d32ed4706810118312f562c7858d056215fc11982df036e3b2c0af8b0d155206745788bd5030631a2781cf030afd2bfe12c8afe9beb332c6fa857f005a163c6658d391b1e163415885170a2a36b42c0847713e23b646588b791bfe2a545358bb518fa383467a810302022a9c7518b0d17223cf472984b71ada27dc5074df58b16150427a84931bea33ac5178abb071e32e455b8333158e2ae255dc58b092615046fa8a2f09ea33ac55d833b174e3b7c55b4d4b9b862eda6eec4650a7e3772525c76b1d692e462c682b11e8a0e3c0af8eeb151627c46eb84170afe0e3c23b8cb11db216341588f4502be2ed47068b910b1a057c15882df0afe00b424e8a4b1a963b2467a819d15f639925c8ca8b166e2e442eb8b129dd7163459b8eeb1721306e2c5802d0466053460d85d718293c2e12c8ecc97ab160c0db857f082e11dc76c8cb117aa3c2c6038b0914ce07e46948ee9048238c2665cccb0a1e163a665c2df1e4928de6288526947728ec51b4f25999e144c59e4b8d90ea322c5a18e491ace323c46d8b8c9e2334d45f24e139b1e384c6054f159e2a16347888f63082e2c0451a8f2502be143c76582df0ed60e146658ae115c6331478c87b91cf602f46c78583056233d45df8f71128a06dc73689351926281463c8f3b09fa150459b81f9180207bc4fa8f75196a34c45a28e5d18563ddc6164c7984b2258c12f81b7169222ec16f88cf0b0616341588cf5166222043b58c7915c22b8c64088f70b1621b45e08f731742321464587c102062d0c7638c8f1c92325475988db11de37c46da8f75166e08f412084e5162a26145f58cfb1c6232f44a94a059ec63c4420b8b01146a3c940db858d02be143c76582df070a39ec05e8d8f1996160c1588cf51ee22ecc5028c93036e057c16f8b311b1e370c5d089cf16ce2c546e58b3714f63d62502c58b1e76281459b8c4b1b26041c7514f77888a12046794f758b1a057c53d8c009927124c649858a9cdb144c5964f259ee23c346e384991b9614242c04cc5870a118c66283851e223d8c2318d8f186a2c0405e8f249e673ccc2c64c939bfe16345368b3113a3370c5d04a0194022742502cf71140930ae6c78a8f182d2b6e56d8e689cbb39743018c2a9d7f1dcc75f4c4791763da446d8c47192639b2725c0ab01622f62615ca3b1855397651d8e5c995703fc7878caa98a72efc7634f118a1e163a78acf631ee216041c28f1509f20ee41de8f1118a628bc7254f738f461eb27b8c41f08022c027b7ce751d4d3db627e84931a5929562498a549ed73af46b34f6990ea3d3a7b3ce6916a13b0e12a8ec29ecb0b7c1248c489e9f39c47a74ef591763bd27b1c4770b012fee5fd85829ea337c47388f5097f70f9c5fd4f6189762de27afc59105be09646244bad81560bd40918bad020604045e94e598fc62cc43f04d679d66359c72c4c398fc216142c18d1d15c239a461c8f489ebb2c240d981fa96c7163c1248b629eb70f5c044857e9eb3163460082b10b093016074803518093d5e16c82cd1899303678c87a51dcd3c462318f109e2f2ddc2ab8f16946f28dc5fa4c138b1e304c2ef8c0c97ff2ffc2c54a0d8b0214241c7847714192fde2a3855b09f62fda62fc44118be10fa7aac9530a622552771c2df1dc52dae5b5858b178216325fecbfd0b193d4e7a68e549ea323bc46d8f4f9cb23d364408888976f34bc5314d6b8b1635ac5db4e5785ea093c1474bfb8b06151c5fd4c7d9a722e9463e4cff99fe395c3b58c709da332b47688a669817302c2c24f499e92161a7a5ce671d413d265df8e3a9e8f16043748d7b18dd3afe73c8c5b15a92eee7338c5b17752b4e65682070412344a5f8cbf10b152ef65de8e2a9e7f161c1ad855d16fd321e2c5832709fa2f1a4f5c7c11d8d27be4f789ea95ab2b5472b876b1d693cd66368e691e6a1d52797cc7b1e5d3d0e6358d7d19023c647a14e2d9c5a15fa56fcf4115bd39664528e589d4f22947534e55914a395270ace15190d39c670a888e9b1336246434a9d953a1ec2571ca9d0f6531e654e8c7898ef31dc3d84d7d98ee1eca635cc7718f135be6b78c6a977735bc5dd4c6d9ade1eba67fccff18d931d667f8c7495ab2b546364eb18a3e3ac2786c4171e193bfe0558efe9567170c2c68ab30136345a4ebc9d71af92fbe5868bee95af2b5c5714b7b96f6163a5b9c17b16e53c7e78f8588960b06dc5824f3b870a365a697c1711a5d3266289859094df02a45374de99bd2) (ReplayFast.packedGroup 6 0x144c2c8858d0a1e163c60d8cff1afa37744f88c3b071e24d40af82b11d96251420b8bbf0f72160c68e898512c61f845da8cb719ee35d47a184010ed62a5c5458e4d18e232a459b850b0b1621b4734803719122bec7718bca9413163c04c8a09182527a661d85130b2216342c0850f0b1e38d45908c691bba0e3c23b841705be057c11f81c903de2d144f48a870b16124c27a8541090a30b45ef850b1dc211145478ccc93d3160467b89e8964327c423b84171602100c5bc4e359876160c2c08477183624d428985910a1e163c16f858d02be25143ab8d8b18d62efc3dc8c7f1a3a26144b188cf0afe1b4c2318d7b1d2633fc598876b1afa31c478c8e690f823b1c6418e3511762d240db87a31afe399c7508e151686323c59085831a3a1d5c67f876b18e239a43e08e671d422d244678e291dca21ac6cf86e910ea3da463188db1d563a12590c8f71e2a325459082031b3e1ba467d8c631b6a21dc7a84e3588ee105c2bf8b01080627c45bc4c3b8b06160423b8417071e32cc2c6850f0b1e0ac428985911d9630ec6588e351e522e6c59882f105da043460585130b2206dc23b8417071e32cc16f858d02be0ac47518b8f1b4e2c245a281f91aae38ac592823d160e366c2c54c0b9cc2162c2498c0a97373ca45a488bb1c6a23dc2c185810a1e144c2c68c1b126a25143dc87571b1634744c28963119e1f844ee86d50ed62fe45708c711afa39a478c8eb91cfa38545a18c8f192a2e6c7948b49119e22ec3f087571b162b846be8f191cfa2fe42c18d1d0ed631c47348eb91c2a2d0c64785130b2238d447b850f0b1e163460d893505be057c1588bbf0f7226144b18d63199e30425cdc58b10da2f0443a8f690dd2236c4778de31be235e46da8e7512962e6c65089e115d1302e5c781b719660b7c0af82b11d46369c5848b4503f2355c7158a39047a13a46058b07194e2a3c6898a790889358e3b58b491176160c68e8757119e358c4358d3710ee3d3c46d88ef1bc63a046bc4d63992a2d2445d8945119e21d47b488db11de378c6f88d791b6a252c6508d6312b6347c53a8e751102222269bcc7115ce1e8c7334e5b9a3a39844358b491176233c43a8f6911b623bc6f18d791cb62b9c3d18e669cc300b4730803702e234da794ce350b0616041c78477082e143c2c785130b2216347658c3b196232cc16f815f13e23ca465f8b3105e20bb40868b910a26164465f82ed05e2163459885811c6a3ca460d855d1bba27c42c1838f08ee105c287858f1d9630ec6588cb305be057c158849309ea15042428e7f15163c8473784b90a16141c6ab89f9152a2b4c5918c09199e36a45d9852f16712e462c5802d172200dc57d89f91b02145c6ff4d818b0600b4598838f0b1e057c1588a8b166e36046ab8ad31b763b045c78ed69d832c340c08ec095eb370c57a8bb6997f160467b89e89c6b160c2c0838f08ee105c287858f0a2616442c68ecb187632cc16f815f056208fc0e48d5305d60bdc10b822105de087471a8cbf13ba2d141008e2d182233d45c78099195e363c7158be11826275c5b6808b142d38b60af82b11c5a3b6c58449e993e22de261dc477082e0e3c65985130b220b7c2c6815f056215fc61d8e9316620bc417b810d036e3a8c5c78da716122c840fc8d8f164a08f4583858b1c62370c4f48db09837143c2c785810a26306c2c1858108ee105c1c78cb30b1a144c2c8850f0b1e0b7c1248aa316c60ac4541815f036e2cb416989dd1e3a15fc69f8e0f13b233546d58d929837306c2bf8b2d1d25306e2c18c1b0b1936ae5848b371b5530ee1c7857f18760bdc7494f4d8dd2318a56dc5831a3a1d5c7638adb0f813ca623b8e251ee23ca2714c23f02da38a2652cca51e9a236a753c8cf1692323a7a6cf4d1d4d33de50f8a21080633da6cdce311a5127866b189e1145a366a742c8cf118632947424bcb92a625546f08d9f0a62112c1ac8367179634d461849e993d22e82730c58f1d963982541c58f04922eca69fc58f1a7e15fc65f823f02be0ac4765824915060b7c5018bb319ba298c7008e3904fe27b471682ef16093bb62c1802d1dd9317e6798c5e944f289c5148b6a995310041c78ca91416375c2c58eeb09c932666348c98999721ac7558b9b1d4d31a663485831dba1602689cd131c6232b4028821503c931a62878c689e3b0e3c78e4a47948e310a6d3c1b71612369a634c581071e31a42c584930a82163c6658d390afe11dc658858d197209645688cbb15a216042c78cb918d2162c6c78a3508023bec5564cbb99762ed463e8e0d01fe040c08089d31b662eb40e1815b1be62bbc6d08ebb053236947528b87085628ec51b8b6095a3163c65c82590b1a0ac46658d390afe16041c78477196231a42c584931b1e0b7c0db8efb14063b2c29c8bb518fa383408189d31e562eb45e9829b052627545688aa91c5a13a471e8da7194e27cc5334aef88962bba65ccc7518d6332c2c0838f19721d5c67f8d7d190231a44358f27190a2bb476c8477140e162c24985411bea22ec69c8d8f12c62a7c634886b199616041c7858f0b1a0ac46fa8d390afe11dc6588ed90b16363c51a840119ea39ac556858f0b1a0ac416f815f1d963ccc11f8c011a2e087c71e89ed1eb939ae2c7838f1db231d46358cb90eae33fc6be8c811e4e32145768d390afe11dc6588a071176)))) (q (q (q (ReplayFast.packedGroup 6 0x258c5cb4aab9bfe2aaa5e1cdf11ca2327c6398a8117922e5c4ad8de11eaa27f473c8a389b2f0e046cb4e7988ea11e42ce4abf957e39e2566cadf1b9d339e5e98ce69ee3162c1c084fd17ca0e8c59a4cfd926a346a73ccb4b1cf13c167288b691e092aae6a88aaa9d4f3af443a8ea71112325473a8c9b194a33f2658cc4d04d62d82640cc731bca3202782cc9b1e0932067448c809da3299c01a8ed09c8f230c7238bc8947f316c7914ed997922a0264ecc73193939e65e48ae49a5f135421f4adf95aa316c56f4e63991e3acc64a8d03193637c47314e5f991e340c64a8e5e9e0b31cc640c95b193b32745724cfd98e637c467e8ae49b9b37345e44c9d972e2f2267eccfd17912d064768b4095872b0c4ac4d019a0225326dacdb5193931fe46e88f098f731ec63f4c6b98d63202639c98518e52d2e4c28b4a979326145e44be395122f8a5dbcb0d176d3db61c08f6c96af2d5c7824a019402164277fceff0b053d5e0db8f569ecb3d942c84b9d98da2e7259dc2e9167535be6368d6e998305ac66049cf939e34ba7b5cf6b0b1931b667f8c6c95bf2b7c73c4bbd8a1e2ef276aced50a4d3c365a18c90977b2ef47868580977b160423b858d071e2cc41b78bbd1db228fc65885090b1e0ac47b8822719ea2b345e18c99043a08641108b5319ad28fe2c18edd0b0131066208a3f14a532ce24185330a4d3dc67b88cb316622fb42c0838f1da612fc2618dbf09262a5474a8ef70b1e02747098ba502722f62709c5810a12384c5664dbf99662cc42c08f7117da36fc2c88cab071e3c1c23b8bd899570bd46554c25818e030c6124bed9ee232cc5988bed082e16342c08bc3141a14241c78ed306de11dc6588acd097e130c5de8e4b1e2a143c2498a55176a2a542c78f091e1e043473b8ca7172635a45838cad151e29e25daced309863b4c25f8a95176929f66f08f5514fa36f27b8c5831dba1602782cc17160e2a3c5d28d6094f329e475d4cb399662cc47828f710b013c167828401171202c42c5802d082e2cc4562849d1bae3a446e2836d0b1a2a24158823317fe16045e1850908ee32c47818e2b184a33d46844ac59e0a100459884031b8e2b12659c50f0b1d2b162c0850915893c16782841719662ebc5804cb3966232cc6f385810a120e3c54585171bfd3c16287858e996732cc2c58b89005a105c5988f050b022f0c284838f176a32c45668f0f1c5e37446c78c6919460bc4086808d163a32b47188d5b036e34a2659c417171202ac5da85809713160c76e85809e2b3c546344f07871e1424200853b0806371c2724acd8b020e3c5664f718a120e1423b8e251ba63dc47834f0d966211dc28a8f0c94df040453749eb8f722efc4f54b3196622e246594b3196623b742c04bb799822eda598c5131661369e5398d931b4e2cdc5a28a3896632cc4287858f183231542c88583196616347658c2f039a072c4e94c2f8b0211dc287858f0b2232cc2c68c2f1d962cc460c8c550b0604a46c58d431ebe2cfc50d810702063cac54d8bd313a60a6c14989d514e23c4c64c8bdb1a9d30662c0857f1e273c4c6594d8b99662cc417a85130b21335e66b8b9314cd3c06249858b1e021632598c4171966160429c8bb493bb36945b74d539d721e8c3d64b3b85362cea521ca43079932c620b8477196132ce6598edd0b012fbe6978bee996732cc2c6850f199e2f42590c50709e613a2652c8cf194938d6136826918913b460d48ed098772cdc11f8a8a99671634287858f02be0ac428985911d96160423b84170b060e3c6598c3b1c6a32c459081b71aa627745988d8b005a08cc6e18e611412306478a8103184e013c66c8e33006a3baa6c5c7571b1630ec59085130a1e1e8c63b8f191aa623dc5a488bb1c6a160c2c08c1b126a31ac5df87b918fe34744c28963119e21ac6428ea10eae362c6358bbf0f7231fc61d8b210a261644287858f0f4631dc78c886b190a162c6a988f7036e306c49a89450b02160c68e858d130a258c46784631afe2c943b58ae111023b8c56d87ad0dd239246cf8e8d1b121f0475a8ec51e96311a750c6d519fe1eb43e08ec71b122d0c6478c9519fe1eb43e0886b169222ec4a288cf0ed631c47338ea110ea3da446d88ef1bc637c46bc8db51d5633ec4a989551a3e2e7c7458f4c93bb354c47b85130b222c845a488bb0b0616041c78477082e38d46588c3b1966306c49a858d0a1e163c0af82b1177e1ee43ab8d8b1a3a26144b188cf0fc227743b58bf915c231c46be8e691e323ae473e8e151686323c72d8bc1005a28246b1886d11022e3272dc7570ed61b546388b491176160c1c78477196232cc2c7815f056234744c28591119e162c4358d631cb621d47b48a0911b601cc47786e90df23cb26a9c5130b2238d461d850f0b1e0b7c2c68d531aaa2fa47924d538b1a144c2c8850f0b1e0b7c5908583036e354c65a8ee5169222ec61d858108ee105c1c78cb3183624d41588945177e1ee43ab8d8b1a3a26144b188cf0fc21dac5fc8ae10f4631c46be8ee71cce30e473e8ae71c2a21dc5a18f4f191e236c6998d651d0934ce6cf8e2315de00d46994b218b0616041c78477082e38d465885130b22143c2c7858d1d962c844f48ddd16620b7c0af81b715ea124c27a8541090a2a2c7378d5703a6076c6104af58b1600b457a4ddd8b0227a447b87571b16) (ReplayFast.packedGroup 6 0x397c5d28ea30ed627f475a8c9b1cce31cc5738ae51d56391a72fcaef1ae2314472f85170a2a233c1b78ebb1c2e33cc26b84d509a615942408e9b187e13ec7704e438b162edc2c64e1f90d6258c3b58eb51cce2b9c75588c31d5237c47288c9f18e62b945e48b9712ba252449c8de51532220470f4a85856a2a12624c50f0a262ef42c4858f05be312472181b71e4a0bdc28a858113e2333c28b8b0f1aa237fc0ec8f1a9c87333c7214b7d85da0b445be4ef999923be45844a8582762a12721c513177a16242c68ecb0a2e390c2c08bbd0b1231240db858f05be312c17a85150a2e354445d8f410f4631dc2c68bd11e3231ac3f18e7d19062f5c5a18881177e2a8454782b117661ee4501815f1d96150c17b88f712c6316449a82ed05e23d5c5878f1707ce2d244a28bf702be0ac42a181b71b822edc1198b7114da309c62b804f17522bc471980351dd63004274823d03d635540f38c1d1b4a021476a4bf78b1621ac5fb8b211c922cdc6cb8ca70daa106c68a8c7117522aac66883210a7a363c687876b1616042458e86e91432332475f8eaf1ab21eb46378eb917763da45738c911aca32544618ea91be2394464f8c7315022f245cb895b1bc23d546b88e791e22297c6b04b0b8ed62ef43f18f4118ee3c6473e8e49169222ec2c08cdf161638143748ddb01a63afc75987ad19223ae464a8875111239d44618ea91be2394464f8c7315022f245cb895b1bc23d546b883671e22297c5ab4ca7977a1f8c7a087a318ee3c6473e888110d639242c0858905ee0bd428a85171aa2162c5908bf7117631ac6418bd716862a3c2c7815f056223dc4b1893516920b7c4a284e909ca365c6538c71175606dc5a488bb148a130c6228dc9119e112c2268a75191e3acc64a8d031be2394464f8c7315022f245cb895b1bc235c473c8da697572ea42c58bbd0b12145c28a854305da0bc41f381b70b022de45558bab19a20c842938d8f1a1e36947588a8903ce33245848b070212278a721c4931bfe162c5368bb6966f0ac459b85091aae390c6c98ee303ae00d46008d3113f627946438de898e321ac2c58881177e1ee405580d10eaa1dac3be8c7119fe399c7348ae71d7221dc6b28ccb118632447548c951be2394464f8c7315022f245cb895b12ba347c4a48a7518ce24e26aac3a716fd3a7e25b8e9e97df040c0808bee9893160462483ff199e144c5bc89f11aa931265de85890202172c69c858f05be16046248cb113e215746958ccf0a2a144c28b8b79155629ac6288afb1a0e2d9a658cccf0a263552624c513189215745de85890b0227c42a183e70202172c69c858f05be333c28a851716f22aac5358afb16ce05746838cb11966149c6798da5188627fc2668dff17e205ac2c64c498a26333c6aa4f418dd23d026aacd550b1e2ef42c485cb0a860f9c0db80ff0206040469c82df0b02312478b85150a2e35442c682b1176e2a845d98a030b1621ac2498bf717060ffc29c8ba90ed6258c590836918f614cc29785311cf2291a63dc8bb177a162407f8bbf0f461ee463d87e315ba2a7478c8e7d17ae2d0c2c7858d02be220447b85cb16660f9c49a81b71a720b7c4a2858112aa149c6d2848118462cbc3748dc7148a2be46e48b7f1d62101c53a8e8b0daa38843aa8d0c9707163c5de85890b960404081858d176e162c5fb849305be2a8454782b114062ecc0af85810a2a145c6a88f17036e31242a183e701fe34e45c1851d0a6614bc2988a51175628747038dc7148a310c6798a411b4e13cc73c4e078b020da42c785310a5e162c2c6815f036e0b7c7038b2f18a2075451d8a41064a355c2798bf51cf2290a5c1cbbd0b1203fc5df87a30f7231ec3f18101020616345db886b15ba163c2e58b330b162fdc24982b114062ecc0af88810b02145428b8d511e2e06dc16f8c491aaa23dc2a183e7126a22ec69c894512aa149c6d28481170628741b48e0f165e371c5228c431b922dfc758844d08962dac74586d514e60c946458c7516122d0c63b8d571e321ba451c8d871cfa2b7c23c8bc71b9e13cc7538d0516be29fc4b14b83977a162408081030b1a2edc2c5858f0b962ccc1f38f170a86149c2408da512aa03fc5df87a30f7231ec3f1886b15ba0b7c5508a8f0562280c5d9815f1102160428a85171aa2355447b8935117634e44a28b791556334453583211d6233cc3b58d8f16de343c5448b83153a258c36a8f191cfa2f5c5a18a611a92331c5de85890b9603fc69c8581145628b46938a750dd213545664cc7998e2e542658e8f06de34ba6a4cc751b4a16242e58493110223dc0db8d4909d628440f3849f1a422c2444b8f231b72373c60081ed1d4d343656b8ea69847308c6868a4519e613945e78a730a12364a5d5c5310a5e14742c58bf70a2e14545d58aab09e6314473c8aee94ff14dc53f4b2f8b020da42c7858d02be0ac416881b71a720b7c5978be31de22cdc2848d931c8600d46dc8c009c1f383c0948d0d149a3102566cacd1d4d29861de83bf08893bc62c782b10b022ef42c48369036e34e46a48be31de2079c082810f16123adc01a8cc9163928fe51f8cfe948f2a3c5238e17088a141c2238a60948f291c5278efc9de30da46a48b2f17c63bc40f34a519c1e04a45284d55977a16242e581030202345c2c64f1186ce3c4268bcd171aa9291e2258a469933)) (q (ReplayFast.packedGroup 6 0x30160158c049cc722ec5a48e62993b31dc6354a899b4a2a2426781e29bb32a645604aaf8da615fc2c086e9155d3d1e3698f470afd340649c8d011bb23274639894515ca2da46e64f058b1e250c7824aaf9af62aba6eccdb5193e2da44a24b03879e2c0a593cb271bb12ca66778b2897a32f44289859097a3333c5e88bbd093616044f88b78977b143c289858f05be2ef42c48ba305ee2f4462485810b1a3b2c1588b7b1766280c0af89f1139e2f445de858917460bdc2c084f51e42313c7b08c4d0972287c5ae81d91aad273e2c589cf15f6313450d8cdf0c0e13e473080631c222c342728c3b0a122fca730cc490b062ef42c481290156398266fc589139e2bec0af82b105be0bdc62784b719be018c7088b0d18762fca66fc583005a162417b82ed05e204a40558cdf16ca034c06b8c071dd60a7c5458cef1b6e0e0411e8c1f142607e25d1cbd10b022e8c4f8849b16f12e8e2878bbd1746162c2c68c490b063b2c6604ba38a2606dc2878581177a16245d1858d1eca2d340358bd11c223a7c6248583090a150427a8ced11ee018c033855d126a1f8c7a087570dd22b540948f1f1e8635f478c8e7d10d63624055858f128a3b2c16f815f05622bf45188b611822281c0828cdb10ea29d47388f5311023a9c75189fc9d4f3a9c4b181e116dd2d362a08bd1090a15745de8c490b0616240948f1f015616045b28b4d1c0a34e427a8ced1cde143c2c782df02be2a845b08a8f01a62bbc6048c511b513d965de858918922f4428784f50b0604a42c782df1eca160c2428e350a8209bc5044c9d9922379464a8939193e25244ae8c9c974716340db8ba30a1e16045de8c490b122a1c5e88e111d3e018c4e7858f1d960b7c0af8def05622dc4608818502823bfc61d8ee297472ef42c489cf1892160c0168bd1025202ac5b28b4d17462fbc74c8da5030a15742a08e73180603540698c5d1c322dea5e8c50f17a128267378c029c572e947154bd1977a16246248583025202ac2c78bd1093a124c2c5858d005a08cc4e78dc31d960ac40af8a0917fe298c7648c2697a3333c5e84c27984e299a5e8c513177a1f8c7a08c490eae160c3748ad51afa16345e88f191cfa2efc7a187b90b1e0ac4501815f1d96162450082f711ee0bd44b182ed05e2172c16f8945036e2d2445d80ab1a3a16045968d53126a1e8c70a8b431eae04240318e111df2352c3b58ea31aae35642c5886b1d6a13a459088751ed2399c27d8c9115ce325475588c31d522f0a7abc58f05be1e8c2c48b2d126a3d5c5e887b905622ecc5018aa11d9623dc0db8b491176160c3748129015634743ab87e319be2c4406b80d30ed63ad47338ae710ee3d3c6488c95176e347475a8e6715ce163c0af88f705be25140db8b491176390c4358eab11863aa46f88e51193e31cc5408bc9172e256c4ae8b8112923abc54989391aae37946cb8e9715312ede2c5802d04662edc71f8c27009e0a7c5088ed10b35390e2c7815f056239847758d969403163c5de85891892160c0558a010926162c2c689cf1b863b2c5b88ba29403144c5004cc18b1202ac5db8cc1139e018c5d14a01977a31242c185890b1e0b7c0db80ab0b0228047218b3b055a096459f8f5f1eae040c57f858b1d72163454d8b7302be2a147988aa117a629c414989d51b4a07740ea81df1ab23dc40828e111c562f945948cd31b2e30927b8c589025202ac66f8b651ee2166c06b8c3d047a28540cd4eb991762ef43f18f4118921d5c2c186e915aa35f42c481291e3e3c6473e8f430b1e0b7c3d187ad1d7238545a18b491c8606dc5008b3f02062bfc4358f69192221d459680ab0b16150412c8f57055a2cec49a8bbf0f72251468e8581174a17bc7028b190ed6019c70888f71d6a32547338ae71d56230c7548df11ca2327c2c68a9b150a2f4c5b78ea305263abc4ea8da51a1628ec6c38d99147a2fd2685c8f7126a27f44ad8abf1b2e255c36a894914ba342a721cbbd1892160c2c4858f05be06dc50080ab1c86097c7418103145631242c18bbd0b1202ac0db858f05be2804721825f1d060af40818b17026a04ec45d87e31e821d5c3748ad51afa04a478f8f191cfa3d0c3d187ad1d7238545a18b2d126a2efc3dc894516923474776886b10ea3da46488a4b144e163468b88f7192a387a515c58b1a961632525c8bb177a1f8c7a08c490eae160c3748ad51afa16240948f1f1e3239f47a1858f05be1e8c3d68eb91c2a2d0c5a481b71402390c12f8b17027604d40558e83057a3bb44358f69192221d45b88ba30046040c69c8ba512c62cb449a8bbf0f72251468e85810b1a345c158815f006e23dc5048c951496163c1588963128a28ac5778a75151e22044448e7511863aa46f88e51193e31cc5728bc9172e256c4fe80e9182d292e6b88c9b18e62b945e48b9712b639446f88ea911863aac5738a4b1ccd3bb60db8583025202ac7178eed030a0a7c6d14e43977a16242c782df036e280456c81031c862ef42c4858f15b2040c69c8b2d11761f8c7a08c490eae160c3748ad51afa04a478f8f191cfa3d0c16f87a30f5a3ae470a8b43126a06dc5008bbf0f7225145a480ab1a3a16042c68d1705622a846a588f7176621ac43a8f691922325472f8a271c3d397e49a88f71692324464a8ad50f5a3ae44358875151e163c1588963177e1ee44a288bb1a3a) (ReplayFast.packedGroup 6 0x31cc5408cfd9792323c67e8c989b3b235c6ce8c7f13b6277c6f88e231b6b39446da8b4b191e3b626cec8d718fe37c47288c9f18e62a045e48c8f1932347c6ce8d1a9ebf06dc7af4bb9963637c270ecad718c221dc70e4c9992ba32625a5c95b1695323e4ad8c989ce321dc7384c7392c631ca762cec5191d32467628c909cab39546484c6d98da2ee2734ce69177139d673a88c495932b242c34b7d96fa1642637cadf0ed631bc79a858516a2316c6b74d9584b20b7c0db8d9516cd2bde27e8af6971f2cc42c24e2b8b122cc42c24cf58b0a0ac467a8e2b171d36462c184691b212b7e56f85849a731d5c61bcc3710d936461ff8d90977b144c2c84c658f722efc6324a95952a1632631c7a318c52b261ab8ac8952b161c2bf8a9506b6162c2818bbd1a7215742428541157a2cd42498b8b1bf637e452c8bc5089629241ce8c4315620f8c5114a95952a2da45de85890b963d8a5b4cb69152b15fc2c585870b0a2cc424984fd0b02374c54a8a251ba60e1454a8a211a592da65b48aa50b0e2fec2bf4b69954a16042bf858b16d216046c28aa50b1230d42c28deb177a040407f8be91d8606fc1588e0b1a7937ae287858e9a7b34f45534ec39d8637aa6c2c5870b1616042bf8aa5177a162461a80ff1ba636145f481bf0b0a34745ad87e318ea1e8c63b8f191cfa21ac45d876b147e373c7b48875177e1ee45dd8ae71d56230c6af8c9d15ba36245a18dcd0206258c49a8541192e33a41588f0517d206fc080810300de37ac2c585411ba632bc69d8da517162de2782cd3d154e32bc69d8da517162de2674c5870b1616042bf838119d20dbc5df87b9177a34e42c78f050ace2b2c5ac8aaf1bb134f62c585410b0e15fc1c08ce91ba6124c27e8bbd1a7229ac01b8d3d166a351c5aa8a57178e299462f8b7519e615942b08b8507d6156c2918a5b18512d6e2c08aa50b162d6c2bf4aa59b0a258c2c488bb0fc621ac63a8bbd186a1e8c64e8add0b0e03fc63b8f191cfa36245a185850ed628fc6e78f6910ea2efc3dc8bbb15ce3aac2898aa511ee15fc2c0858b09fa3db42c485850b0e162c2c0857f070233a424984fd177a30d40808d3917d22b047618aa71bd6389c6a383cf0a822cd452b8525170a29a2560c5890b0a144c46788bb10d630d45de8c750ed628fc6e788750b0e03fc5df87e30f721e8c5dd8ae71d56230c46b85811692327456e8c771e3239f46c48b431ed237347388d8512c615fc49a8ac105be057c7008d5d040a2d146788d71194a143c4a24aa59636373445d88c3154a2a4446788d7169238dc6808935165a2c9c4a18c80955f16042c3886b0b1615fc5738aaf16d61d5c2348b0296d721ac5b58c8c986b144c2c84f638a2616426c2c57f0b0e36142c48463177a34e41c28f6318692fee2c584fd1ba62fea6c2cd8515da15fc5de81030202162c2a089dd0b0e374c5bc4c5f8b0e2ef469c858b0afe0e04674836f18bd2bb66c28aed19ce160c2c58bbd0b9604040818bd31c12360c2c3857f049e338c5e682d3036e13f42c282af1d9e3c0401b8e57052a33246f6858095db162c2bf84fd0b0e2bb42c1832708d22c7c5fd4cc98b0a07f41008cc91651339e5de81030202172c1278ce70b092bb62878587177a361407f86d318ea1e8c63b8f190b0a1dac51f8aed10d622ec5988dcf1ed22c6c49a8b49119e32746428d891686323c64b88750fc634742898bbf0f72172c69c858b0afe163c4a28df704b2026478b85810dd22eec5c28d7b1bfa2b9c53a87571d562abc4618a9917322b3c7288b41193e24e44a4895d157e2b0c4408e1a93bb29ac4ee8b8a9637233c5a48d0297771dac2c2857f0b0235ec5dd4cfd964e33f26fec58b0afe0e0467484fd092637f25decbbd0a261642581cb030afd33c61ab83cf19e12c0e1ab8b029d9f04ec7674dfd8b1615fc19384691bfa2c6a652c57f0b0235ec37488cf10d6162c369876b17762b9c7558ca5192e326c6398ae517922e5c4ad8e51154a2e644618a5d19c222ea6fdc58b09fa37ec18f8f609bdb162c2bf8ded15123502670cce10ead2ef65de858c958324d456049f18f463b9a552c8cf16922a925dec57f0b0e2ef42c089f11c892ef62898bbd1c4a162417a81b7167e143c2c74e258b0e15fc712858b0b0a29545984e258a2638927b6c5830b1615fc7b68d729c4b2ef40df82f3167e143c2c74a95952a38925dec58b0afe2ef42c183270b0e11a427e8b1f17f7162c2c1832708d22fec5aa8ba8963f15fc1a98b1e977b2ef4287858e977b1604289858b177a2e8c2c28ead0afe23dc2c482b102be0b7c3f1886b0da631d43b58a3f1afa31ac56e80ab036e233c4b188bb0b0e35ec5928d971dc607e47778881195a1ba47a38bb11e6a30344f58d891c922d0c10081fd165a24d40db82df16fa1614158815f199e143c792894518220bc45fe8ef91cc62e046774ead85be162417b8f24963729a41ab8b1a9747144c5d18ead0b012e8e287858e9ae735cc2c14f6d8b1615fc1938d4116aa0d4c5d44ead8afe162c5b48bbd0b120bdc6678eac977b161c5de8b310b092ef62bf8587177a15fc2c5840108063db42c04bbd9c4a16026afcb491d5137365a48c909583340c5608dcc9c8b162c28185150a2e29947228d5e990337c46488a91193632026e6cc971e092eee36986e91e8e2eea5b4c5091b2d))) (q (q (ReplayFast.packedGroup 5 0x1e8c0af81b70afe16046bd86e90da62b9c6308bbb0efa1dfc6ef87b901ee03fc5a38a3316fa2d3a6b7c8f71a8a22046814e2b93b6163c5de8e2b0f461b4c63a857f0b0235ec3748adf1afa2a542c68587171e1f8c7978bbf0eae31b46b78ec71c7638542c18e2911ee2ccc49a8b49119e2f044a285850ed634746308e711d8a325471887b91c3a3dbc58d8df11ca2327c6398ae51792326468d8de511ae39d44408c649c630b7c2c28a850562057c0db80ff168e2ec45198e309c5738ac2c34e29977a06dc2c782df152a16346e189db1c523a24720806f04c22d9a744ce2b0b0d340e7388eb31a0637c45488d1115d6235c6f28e89193e31cc67e8ae493b716045de857f13b60bd4749858693b715fc2c08bbd13b60bdc1c088f7152a16345e086d318ea35ec3748adf1afa31ac4408ee71c062bdc28488bb10da3d242c187550a8631b46428c8b0b0e1e8c5df8dd31b2211a476e8c6f1d8e37543f18e3b1c92289420c8f6b1a4635345648aeb1ae2357c6484f49977a276c17b857f0b020e047738af710da380c45d850906de22043b58f470b1a161447b82ed05e22a545e086d318ea35ec3748adf1afa31ac0558d1d1cd2321464585870f462efc6378ec71c923acc68f8f491a462bac6af8c919be232427a4c7a30b0e3d2456b87e313ce1d5a68fc58f0b0a0ac42bf85810702254c4aa8d1f0a662dd45f28bdd174a11e423a8d8f1d462c1c4fe80e7151a140453e4d8d8b0a16046c68cf914523a8c6078ba51eb62f92773c8810ed616145de89db05ee23dc54a858d17821b4c63a857f0b0235ec3748adf1afa31ac2c788cf16922cb449a85870f462efc5988ee718de3b1c3f18e3b19062f5c75e8ec5192a2ee42c789db165a24d45de82f711ee2a542c68bc1119e2d243698c750afe16046bd86e915be35f43d18ee718d631bc2c38bbf1d8e320c5eb88810b0a2cc43f18e3b1d7a3b1464a876b0702251468e8c7f0b0a34744ed80ab0b1e2cb449a8bbd05ee23dc54a858d1782233c5a486d318ea15fc2c08d7b0dd22b7c6be87a31dce31ac6378587177e3b1c6418bd711022cc43f18e3b1d7a3b1464a815f036e0ac43b582ed128a3cfc3ab8c611a223dbc58d8d9d1be2324473a8b811d0e3194595809d1986393a63fc8bb1ed62c6c6f88c9118fe254c4aa8d1f1bca14cc46b8b7515d634446918d3918c12ee62c187551e7e22ec7b58bb90afe16041c08d7b0dd225143698e5118fe327c6f28c7311ae2a045758bc9191e254c4aa8daf1a3e14cc7798b751a4630dc2c34c91928a163c5a48b2d192224d45488db4981f303c53b8af11809276e2bf85811d26161a63fce89193e) (ReplayFast.packedGroup 4 0x3b743f18e7d19062efc3d18f671c76385454a82b11b1a380c45d8bc117621ee45dd8ae71ce23acc7868c95177a38bc4a282df150a347c64d8c7315ca2f246478e511be23aa457588811a212ec62c28bb1018a35da765c5850b1a276c6198a951d962ef2636c6d318ea15fc2c08d7b0dd22b7c6be875718da31ac2c385830b0a34743b58b9d18a6320c3d18ad71c2a2a542c683810b1e0ac4715836f186602ac2848cf51b1a2efc7208e03117623dc5e08bbd1e4a03fc08181010f7227446318e59020a39c470e8eb31caa2bac6af8df11522327c59689349e4b2ef44ed858f05be3c9264fcd5f1be216342c78585056230cc0558e2b0b02142454a8bbd1c5e0dbc4ed89451ca2327c6398ae51792323c75b8d1e9c832ef454a8c330b1a276c2c28ecb8b1e370c7658e40986715fc79cc5811e72161a715c57f0b1e2ef44ed8a950b1a38ac61985870f461b4c63a85811af61ba456f8d7d171e1f8c79789f11cfa3cfc45d8bbf1692233c6e18bc1128a16146378d6f13b6163c2bf8a950b1a38ac6198bbd1b8616147658e4111ee2d244678f3f11761e8c3698c750b0235ec3748adf1afa161c5c787e31e5e27c473e8bbf18de38ec70a8d451782251471887b917762b9c4408d029adf3b2c71d87551c8238546b7858f177a0b7c2c28a850ed6)) (q (ReplayFast.packedGroup 3 0x3b342bf8c33154e161c5358dd316f130ce61989db0b1e2ef412c8ad89e733ce42bf4ecd98662a544ed858d0b1e2ef412c85851d9a160c2bf8f5f16ee161c5bf8b3106a616246ca8a6b16f130ce619857f0b0e38ac6c88dd316f130ce2bf8e2b0b1a30cc2c785871ba62a545de8dc31d962a9c5358b789d973b2c63685810b1a276c7158c330b0a163c2bf80ab0b0e3b7454a8bbd1c5e2f9c67a82d3029a09241518a6f17d62cf457981bb05b60b5c0b880271d3a13f46b54cf58b1a276c715858106de30cc63685850b1e14242bf8381015633d42c389351d9623dc3b58f470da635ec3748adf18ea35f468e8e6918d6) (ReplayFast.packedGroup 0 0xb0e2a545e88584952b143c2898a950b1e16345de8f391b86)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008280800400000804000000000000000000000a000000010000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008280800400000804000000000000000000000a000000010000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008280800400000804000000000000000000000a000000010000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 85, 87, 174, 183, 206, 219, 227, 229, 235, 250] 0x40008280800400000804000000000000000000000a000000010000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)

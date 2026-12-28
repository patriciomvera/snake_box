import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc778df)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10d613424)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x101dfc260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1288a0)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba354668c5)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0xee1cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13583a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd259d338)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1328b4)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbf57723a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d452825) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xea19422825) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728e3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11be3026e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfedf625e)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744688b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb6565234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x13a844)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x1422644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf55e3258)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615428)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf21dc33837) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19222424809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11318f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe6dc6250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1378be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe0dba372)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x113e2043e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e42c839) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e899) (leaf 0x153876))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2d44a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb4561234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee1d439853) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc157b2f4)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x106605262)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11de34270)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xffdf83ee)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10c611266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf15db256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb8569236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x125643484)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1322240c809)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x118e2a26c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfbdf025c)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2dc4f897)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11361f26a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x123816)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1398c2)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc05792f0)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1161ef)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12681c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))) (.fork (.fork (leaf 0xd619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x138840)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2844f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xff5f725e)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf24e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10c163) (leaf 0x133836)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11d80a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c460881)) (.fork (leaf 0x1722644a889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12d82a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12223c46889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11ae2e26e)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61cc29833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f88e)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12f8ae)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da394568a5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10a60d264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb5563234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x122e3e272)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11e88c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x5702e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e8ac)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x2bb))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x111e1c268)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd159b244)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x107607262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x130830)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10ce12422)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12589a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10de14266)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1025fd260)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11862926c)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x5d03a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1358ba)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd2d9e33a)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x108e0a264)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x139842)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c434831) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbfd782ee)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf7de825a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023c440871)) (.fork (leaf 0x16e2a4538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac718cb)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619431843) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x14224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe7dc838e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac728e3)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x107169) (leaf 0x11c63126e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2402803004003004)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfedf63ea)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e821) (leaf 0x1548f8))) (.fork (.fork (leaf 0x103163) (leaf 0x10ae0e41a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbdd742e6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023f460881)) (.fork (leaf 0x1422644a889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf5de4258)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b124a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba1340e80d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150870))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1035ff3fc)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x11518f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe6dc638a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11a62d26e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11f80e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfcdf225c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12781e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x17a2d4568a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11462126a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb4d62234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c6586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0x106e06262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11e635270)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1005f93f0)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda19426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf1ddc256)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738c7)) (.fork (leaf 0xde19c2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x104a07) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10e615266)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21dc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15222414809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x102dfe260)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe65c5388)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13783e)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf03de)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x19623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2026a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e434839) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10960b414)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11a804)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12163b272)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xee1d439863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4e01c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12689c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1298a2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1388c0)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2844f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xff5f73ec)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744888d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x124898)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1338b6)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf0dda256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x125643274)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11d88a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12d8aa)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11b62f26e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc658523e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f88f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfe5f525e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d418)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12363f272)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0xf61dc39853) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc2d7e23c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x5a034)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfadee25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1111a7) (leaf 0x2bd))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x132834)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439865) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1308b0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x126e46274)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc30a84de88c30eb44c083ae88bf1cc410544598de2218214ac295124d07be0f7892288af10cc496444f8d861bfa225c9170f521472224c25d04ae0802130c26704c1111609883a6887724b43048421918622aa20fc5e50bd60e5a20dc2170b0216dc2bc441983de25cc0f4441782f62472209c64f0bda1ab21fbc6890d1e24e21efc8b112590f761a4843a87b7148448b43d988a610ba1ebc7b30f6e24e21cbc769072d0f563d0879912710e9615e82bf04010e8e0d98751072f1db410843958a4a245a130c26104010e4e07680ef041d0e4622a842e871f1c4c38b820a871b10bc1c5c2b9056e08020d9c74d03661d4219ec331067a0e1e3888790870b0a6c150820e86fb364c6d142c385862fba1bdc2c317d90dd61618bea86e70b0c5f4437185862f9a121c24316150dbe1218b0886ab090c583435384862c121a1c2431605093e1278afc8683093c57d433f849e2be2193c24f15ed0c8e1278af484a30944570430d84a22b7a184c25115b90c161288ada8607094456c430180162b42142c28514fd0bfe1428a7c85fb0a1453d42fb850a29e2126c24d14bd094e1298a4e85cf094c526427384e62902124c273147d091651882450492288a16ec245143d0b5e48a84c4845b08b4369892885ab230c278862685a30cd406f42cf85660802166c92707f60b2e11e828c85930854274871f09bd0b1e0718918858b3004601823f847e249a161cbe300022f92160cae30b1e2b9215dc63f0c82190c32282110e161c3449c428b82ee2472144c91d007e249a143c7e90fd6082a13cc91b0bc2266c2ef425195aa085c56b424f95e22bcc09ac91d026a166c495424b961a2c3c123c15d1239090e57f821b160109065608abf152a258c54b400b9506002c1418285157609045378a7f151e002c142824d1576090455e8aa3154a2a5454b8a8b14fa0a1c5364241955a2aac532895b14cd002e144828b050a2a041418a7304f2298c1298a5504a2090c123824b049e09040058da11b3e2792005c00b13e509061208a00849f093c505424b84962862123c2471451090e1218a3884a30944523428b95062a4a144c285050609345538aa9152a2a5c5418a8f14fe29c4143ca5f14ae255452c4245848a28341098a0e848b0914508428594ea086453b4283849a09e4530424d85060a141268249048a28cc51a8a2d1442288c50e8a110276283a142c27314850a0e1298a5084f309e41398251148909e61298a5284e728ec0018a3c84a7292410a8a4a84a3090c1268a368487091c1218a26848f092c1238a168497093c1258a08849f093c1288d9f1b3a278a128c00b13e1093e12089fe849b090c1248a248487091c1218a14848f092c1238a068497092c1268d9d1b362782126c00b13dd092e12089fc8493090c1228a128487091c1218a04848f091c1248d9b1b32277a124c00b13d9091e12089fa848b090c5018245048e365c6ca89da848f002c4f44245848227da121c243048a36646cb89dc848b002c4f5424393f2090648989f48017243c4f340098012266400542238012265c005422180122654005421f8012264c005421d801226240054007801225e40054005800a2524003421b800a251c0034219800a25140034003800a250c0034001800225040014217800224fc0014215800224f40014213800224ec0014211922a244449a420f9226243c499420b922224544984201921e244c49741ff8016243400441e18016242400441cd920a002a0e5c9010015072647b800a838f23d400541c59136002a0e1c7c7001507063e2800a837f1f0c00541bd8f82002a0ddc6e9000d06de3738006836b1b9400341b38dc6001a0d8c6e1000d06be36f8006834f1adc00141a18d6a000a0cec6b3000506663578002832f1aac00541958b62001a0c9c5af000d05f62d6800682e716ac00341718b52001a0b7c5a7000d05b62d2800682d7145400341698a26001a0b1c511000d054e287800682a31434003414f8a16001a0a6c509000d052e26d800682931364003414789ae001a0a2c4d5000d050e26980068283133c003413f894e000a09ec4a5000504ee25180028273001c2508004826f001c24f80048267001c24e80048253001c24d8004824b001c24c80048247001c24b8004823f000c24a80008233000c2498000822f000c2488000822b000c24780008227000c24680008223000c2458000821f119400440f988c6002206dc413001103661a1800881af0d0400440c784a6001205fc251000902f612780048177092400240b7848a001205ac243000902c6120800481330884000408f843a0002046c2190001022e10b80008113084c004408784220022042c1510009020e0a6800481030524002407f828e001203ec143000901ee0a0800480f3045c0004077822a000203ac113000101ae088800080cb043c000405b811a001202cc08b0009015e044800480ab0214002405181060012027c0810009013603e8004809701ec002404980b60002023c0590001011602b800080870154000403580a20012014c04f0009009e0268004804b011c002402380520002010c0250001007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x85c08d4345843a0d122d9c21b0b651ad610a805c8193032448b40cb8196245a066c0cd122d0346068891684ef09dc492402b842600aa13ac27512490956002825487430e844944399873224a21cfc39f12510e761ce892887530ea449543b1876224aa1d7c3af12550eb61d6892a882b087c20a417982f22472029c00300a515e610b8578851f0a3c493427d84fa2492359c7fb12511ac63fe89288bc3178448d45db8bb6246a357c7ff12511aae37f89248d53088c47e46a78e06249214bc297124d0a3614689268d4b22c449646a18012241a343c8a9125919ce33989228c3b187448f46858fea24a2340c8b3125919ee457892c8cf322ac49640e181c2246206fc0df123110c6218892c8cdf07ac49141ed83da248a20cc419124515362a689188cd7085426f45518aa224622a4c5491231153e2a789188a97152c48c44bf8cde248a184c66b12450bf60048488806300c449284bf123509ce18482fd15922b2c5608abf048219e417e8ac904822afc5608acb0ab62ab45588a9b150609ca33cc91701ea2aac5588a9b150609ca17ec2fd0cf219ec17e8a8304e62a7454282fb02f6171417382490be20b7450d894d143919ee17e8a9715362a0c1394679952a2a6c54182728cef09ac13882008adb24b447286110ad9199e495845b125604c42544663922e19fc27883da8cbb1e2c4e3879088f7002423d848881cb039448c4291924e0a3414882310052083a2f8c5f1145d11062208d668cb711046b242fd85fa2ada2e2c5c514b505ee0bd8a688cb3222443246558e022492242c86b10e2121218dc3170636249436787548ca335044468d42854731541518c568c9f086427787810a2d18f65c586471719151e651876f19490ce610383390a8e03820ccc78d03321d32315cbc9040e2f1a314cb9917162e344ba461b8eee24e213fc67d0cd909ee11e83b080d7249413f894b04f501960358065051505fe0bf891c8c3322f445c89388c2f1dac3b3893887b30f6449640d3922e034c4a580ce8c271bd4303c4b30dfd08362db85bf0415081e1038607041a2472303c6a11231081e49182070d4a24622fac1a5034608022f9c5050a910a4e14989268b3b17042e1820a873724a41a883e907350eae1d5892a8953101c2ce4301842612a2141c5850c3909462cb86410c69093e38f871b041503a648c82c712b203a2126cc55055a315a121c78f13921e2a005c5f30bea090c127825315de09440058a83049a2a2c1808241153d002e180824105062a8c55c800b15a517d61258b188be72c6c595430d84962c5a129c30d0be60bf455c825305062a922f9cacf05fa2ad45558aad159a2b044b28abe85fb094c5508a8304e709145434253848a0934546424585fa17cc2fa825304e617c412245f58b8a29722f9c17b14d517c6493891d145a010451545ed97aa001c5eb45eb981e001460845e3983a1bec60f45df99a60cdc66a45079236141c4948d37110a34e2283cd3707e234e2220c5071ac611046b045078a0e24b217fcd8304463612142cd8b00123632141c24d15220a140bd828314dd093617f85df0b8a09322efc17b14d9171652b891f09e62962125cb0d0496248c2e28b0e8bbb247c46085d18b1a18720bdca6500e6299a0bbc4af0a3901f648e817700fa05ea2dec219041d16c611b826b0449097e000825f045208922d7c91f0b1a247c46086910c4516b6311891e878b346c1e28d1c8b5721d443145a9895e12a22d3c9290ff6270c3fe45a58c36247a2d1c069041d1686651877f194915b649688a9139622c2167c2af059d1106220856d125110d621a892c816f0b6c05b82e08b3f246414482d1124d167611e83a68b371f5c3ec820a8b23177448d456f848e16f4491456d91a6247a0a6c9190a9605342b5c5550421148e29189168ad30ee41dd820e8acb025c04d82008ac70db41b582008a871c2438782108a7b1d444e18752829b24642a5814d0a9114e63fb89288a6715b42b789388a5720dc4198831106a08442b4856b1271149668d88391a3914863bd878104210d3e42e85210a4a0d3c42e452590ba1f9c49545218fb624a21f8c3f110f6249228cc92b046a0ee428ac3b112d20eaa289c7330f1514462f685f11271143e48e8927093e100c248828d02ee02d403e820e88bf1ccc22f450d924616d430b866c8a171bb410545098e621bb43c645079ac223146b144f58d0619b2271c6ef0fd2217a26ec7e50fc6082a26dc291124d13665a18b5489af155c2ac849a89ab1b2410840e781ce2462242c8db0909079e0f3892289a70f2c49b44d18aae179435644cf923a06044b48416899b160c2bc44cb9a96087c6a644c992de079a234c92303fa11a2262cd1b1a3a210c4228210898703a448c44a784221b243aa407380e6141c48c44a598f2322a251ccdf043a338224ecd6d0939038e48c820301c512861ae842e893f249c2018290891b12346bb449d891a35d219bc337124d126e46f88d712711266414892a892f190431d416f923617740b785da892b16ec43244938b120842248c91d0806105a247cd1b077a3472246cd71044235ca245c3fb1255121e30c861704151216470893888eb1854309820a88db16ec43244699246066c0f2418183022472233c16302e20842225c9170d06112a232c9230b7619ca0f4c1e9124507960f2892288c7)) (q (ReplayFast.packedGroup 6 0x177c24686fd05ba12741a0487d876a24da43dc643042121b6102893690d32da45bf4859924a12e443c86a78caa2704353485789d219aa42ac4ef0ead214e272866a90a312e432a814b82961642417c6c3028d20b62a889a70a9520ae49288730d9e051e35581470d81129e1d1839709de129a414c4b70aaa148a3eec92910e61f2c3ee4827924a12ec44086aa904b140433543f387e60f82411c9170f5e12ec40cc91709e21a3436e4811924607cc0fc841882a318740a885ac901f245c2a984eb07b51f7649487c50fb91ffe02b805501a11ff6228845d0d0d1fee2cb86388ff321b4433410d8d9a1a12085c10d021624da3fbc309136619c23fac91709121f1425a83948fdf0cb404a830e8b7316e42da820a8c9713e432586328fdb12cc180434d869a0d2c10047e78fda24b41b4c3690fce24aa3efc9170cfe154c27587a907b513362da84cc892f165c24b47dd92521abc35886cb0b1608420dac6b1036a14e23edc67d0fa716ec33a47c989f2190c3e3c63b136218da3e2c835106e084227ac15b123615bc27a435786ae0d1c1ae8929118219e203bc23b0d8901d603b8075085d1f0e09586b68f830d9c1b282008f7f02a4196830e8a2b145449547ad925a22fc3ea86788da300b40af802a8d171f743ef820a8caf17f448f462b8df21e2a116c22d0da22492312ccb1192e31ec641444792560edc22383b08c4733ec686437399de332c1b9461b994e32e22f8cc7f193117b663f8c928bd7316c63842c5858a31122f1cc31188917166188c4a8aef17b42f1450797222e9a268c32316f5132e5b28b7a88272d945c0427f84fe2d521b8cb21166d092e1258b30864f2c8459842e785ce18ac62e42e7858a17ac62342c5858a0b9c193837117f10b161628c3285cf104c1738657177d104e20986251751104e1a1862317250d0e191861b16f90c8e19185f116cd0c8e13f85c516ad09fe13f8343168909fe12583231665092e181824b164505860ad892302c209fc48d44118d16001c26843d38d12001c20942238d1e088c3d68887119e23f21bec8fb0aed0dbe20883d2848b09141b74249848a2ac41248507158d0c0e122830306fa2aca220c4cb08811bfe26586fe8dd71bac37f47b19a3234a23d3cd171a511e7668c8d268f37345c693477f99ea341a3beccf51a091dce661837a8ee3328465a476f993e32d23b5cca119651d6664f8cb28e5f31e4646472d98a2319a387cc5318d11c361aa8c3c85872ecc161470b976a0b0a384cb8917391c1e5c38b9c8e0b2e245cf470396ba2dc2005c00b16990dbe5588302848b0dbc1228a8886df2a1454e42859af60a121a0cd7905090c366bd8d7e85bb35e46bf425384a62ce2005c25300162cea139c2dd1649094e381830d06de0d04139825315d91c0e16e8b288e030b7459342859afa0a12246cd6f091911066af84408dff3574220465b9ab6196a37ecd590cb5132e69a84ca8dd734cc26545b19a6216c22efcd2f0b6112f669684bc86f733441bd4375999e0dd2251cccd0946177c66c44a389463392315cc430bd70b14617435597fe0d521a9cbfd06a50cfe5fd833e8bc72fdc19342c586e2178c2f58bf5058a30122f5c5eb1825178e2f18c2085872f14161430597860c1217dcbc105f517b65de82e686e3195c1b885ed177618ac5e545ed8bda2f6232bcba50c4b2e3c311cb790c372d8c2f8cb530b8b2d041a1cb2f0647092c58f4303958a0922125c50704960d0c1918ae715860c0a125c24b1621141e557837d950a2a620bdca1d02f50bfe50d817a850b0df414282ff1b110a161428d9086fb0df428382ff1b0d141e1428d8e8997132c6a485071a7d132e2658d528b6316c46a385071a7916c62658d50897b12f46a285071a7512f62658d4e86f70dec2ef8cdc86f7128c674437586ea177c66d43758946339a1b9c3730bbe335a1b9c4a319c50d561aa8373058a30321b9c5eb18350d562f18c2886a70d4c1aa82c518150d562f58c1886a7178c613433f867e0d4c1628c0886a717ac60b433f8bc63092193c327067e0b14603433f8bd63052193c5e318450b0e16183270c562f4a193c5ed17c10c161bd83050c562f42182c5ed17bd0bee1ba82fb0c562f3a17dc5ed17b90b9e1b982e70c562f32173c5ed17b50b7616e835504e62bac19f42dd84962c52124c24906a60c9c1828ae88493092c589417b85f605ec2e282e704920b742f84363897a00c448b435786c624ac1ab87d3125116a666487a5198d0e364968451071914ce6518ca50b42186a13dc92b08a209ea204c8650812249a295c0010b61137e10985a8899b085c266405d842a01bc02e4489906220cc299852a844b0004114834b0449046e10b8155025a046a23cc21509bd118e10a846287ff21bc4448862865f180c164400987fe002419784790911147e171895905bd0e5648b851f13420e520f5c92303ce25b40f54517923e18944d18622887313bc10c86570efa145a219c92d087225cc2194437886e24b2217c42f12591ba621c892c874f0e9c49546218c42247a30fc61f123d1ab600386ac8d77000435d46e78ff224a2372c82d12551b8e413892a8443088447c46e1904624aa36fc82b1255033e06789168dbb147448b46db8a3e245a338c671124519b633689228da7086428b46c580020892360c70712491ae638289248d6f) (q (ReplayFast.packedGroup 6 0xaac49343738c360dca285c6f30a1526164968431130a10da4d6c91d02b626b246ac8d5123d278e393820b0dee1e2a4f0c4e50bf6272a4efc58d10ea14e24dbc9b70b4921f643e8101020e15a205ec0bd041d27765ba863d16fe2e524aac91b09762552044c917152e0222447c5df12de223a4edc91f0c820922393c7270e56082a4eac6f70e4e1e324e5c72b0a0619aa47bc3e711ed18a65cd862916ea2dfa4a2c92704b60b32284c79f0e3a2514284820a938f07b44b081e492fb249c149897d09b5130638e84c0938712bc18049c1922e1ea425d86da93731c744c0c7a30f19134e68d8d1d078a134a2c7c58f1235210e1de83cd1256083c421898093670c7449b49b192de34024d6c403051526ae2768210877f0efc41c892a92bf037c4af80e0934b18444d0c8e71169267e27386c704150b7e170897d05bd264e08a81111326248a318c69b0c611b9e19a8926893f00fc24f44918dce24a201ac927123a00dc20184db006a12424cec929117e1f3437349998cfe247a4cbc67f09e21b724cac84d0006083a4c9c67d0b7219b2373c6e7135a1aba4c8c61111ca22d24c4c00305de083a4c3c12d074d2606001821092ff1b6435d4979918222d2315c7a90f19121e3c5862b0dee121a4bbc923040e18443fb45dd840e18e20dbc1b7123d112e48b84bb089506de30285dc809b0b1c02680de81971b040a381b704210146065805101990fce1f183f28ad7154c2b5454f9232152c4d2854e920b1ea43c748b181e203cc49b487f818e083a3b9c91b07d224a42c688850bb51d3e48d858d10ea176a020c041124d0226120830312222aaa043c089010e105a386c21b04211c06482874e85ff0bfc458465185fe21fa2d4c5a90ee50dce32885a906e512f617f84bc894716a425142c185821c022bbc8af0aed0cfe457833e86a722bc1a942c5915e1c32139c2c104e5094e160825282f705ec16088af05891346160817b09a10d0e160817b06850b9e0bd82c1115e0b9c638424b82f60b04125427f858205ec13f4303858205ec1814241858205ec1204323858205ec1918b808e07002c38146eb85fe1baa220c2ff08811bfe17f86fe8b630bfc2d845df85fe177a3bfc6510efd1df6328877c86eb16a41ba437b8b5233141bd49718ca233c24b7c65119e525b609786b692cf05540ac820090d721ac438893892cb0cdc3dc8927047a0b6a483c74f13821d42391c7230e4a082a232c7a3120d0bc6308846485d30ba4178893689e713cc48f49638ffa18424aecac10ab62afa4adc7cd0f8a1ac2345c68b04161b1c40049599246056c0fe81ec92af1b3410849558d1a176a4a6c17b05822cb413f494b8f461e324a4c29d053e24da4a3c38504660a5a4a2c6f309831e7c3c644ad898212b41804943923a07f4098817e928331044938c6318ca24fe1518c49185630d249ecc5f18c20a8c61585e28f630bfc68a88f50f621bfc2ef8931891a1bf424e8930927718cc4db8630848b1a6c30782448bff17fc48f493590f22242499c64309f218d21e0c839078224aa455c3370519221e363853880170b0458d88ab0015194667587e719d90b0648d82c1123d0bfe328892b110e24720bdc91b02f60d8c17f49319b020a12455c27304a513fe27f866a819f013402580ce836324942598613036219521fdc3fb07c107de0fb88ab0c3912a6254892a909b213442582108817102c1fe8860925f056c0ae885e924323943f088b4922b0cdc3dc82e2922700dc2b446bd8d7a1b5435d4911958203d455f46cb9252249436586c103761a12487c09f0f19243611e832b05c51b2636489249217082c26e8599083522ee492879f117515263ea88b4828315340a08548905324b4473867a896f245c2aa84b71052267c36d49098aae156449c48299052245a483c4f10e9924164d08754920724642a984f90a9924061fe83e088f313fc23c4883910623fe1f8892891fb19540d886aa82e318740b8862080c708e4362405f80c6017a47dc647049123e62af855d12711ae635c86c0854b0a9410748f787c624da44ac92303fa225247acd231a4a123c6848d0e8d7f1afc35d418f967a063c59f44619256049c1dd846091e72cb419348e9923e190c2778249923e187c4d58620848b13fc3184241848a090412448df806212ec06548ab9156247a46ecc5f186a312246ccb3d0bd22cfa16ac5870d1a0b5225ccd1b109a347217acca305ea32921d5c92b075625fc1d7414b8972052c42c48d799fa343a469c45d08a219ea463cb6116d1231610181e88af708342bd452199461484652416d8c6e05b4318468990f2217a2d6c91f0b0e1a242d641538eaa054c3a648bd8816247245dc22d028d22e61378269040122ce2c0820a9153247c32088a8916324ac685848f0f36344c691887e915f2fc41168bf290fb0edc43e48ad8d9e200244cc1f503e624da2bdc57b0af118fe31f8898913f227c49546c98d921b040db87548d73267435c47fb8c821fea455c58d123522a648f81f70b5a161c48d48a195822afc0818109041d227e11d851482e705cc2d6489b91362462202c205080a0bf244ec18d0829226e10180de9133191449c46b5993632ba02fc05f0d69225e6578cbe912b056c0f241458bb605142f0489390de21dc49c4891841a217a447cd01111b344c69148879a82102c6a1487f8dd6) (ReplayFast.packedGroup 6 0x299c37f893094f324044954a77800e24da53ac8750b76217a539c87512351eb6496871d0f5922f645e83fd10b929c65318a83163609fa537ca51123d0b7e1c582de8fb721d443240bd8d3601662fb87da8053016401480bc8667246c04989190d3629bc48f42fd86660bf2537c5f70fb529b61c083b294d724b438e8a1694d31144308892c94cf299c4958d6911e235aa533cd6908ba35aa314cb850c51127e24f892682e706540b94a65890219b2459c4af1165188630e84670c41298e5a785ff16a1294e4968a53085d298607d80e0946f32ac51b4a5f995e295252ec9b11a2515de49488350d5d141e283857686c70d8c48d4303925220d4248408995060c0c0444a5b8f3e2966127878c94af1a446264a55941e223a37ac6ef0dea082a529c98d08692946300860304150c0e181824112ba2ab24e2c79f0ea9267e380899f0a79261e49587c1047a261a08dc7c102351b7e2e08578893312644e286de8e1b0bbc3bd870c88c701cc2314a4f85f62e545d54a3793e633f217dca3705f515de51b8576860b28dc182470b946e1c2a161ca37058505ee51b817a85cf28dc1734a4d8b1615aa386c70d041d08be11786c4814f029c01c802a949724ac11e827b00fe0e9a4d0c7a90f192256491847f112906ae39489a0835306ac0d4828a949304c41d94045808a012416d4a4785c6013c16d4a4588a211743524a43922e1ebc25d86dc884324b438e84209483246401f889a932b24b4394868692c319fc33a48c78fb228022eecb990c5218f446344c9923200fc07441e983d213242ee43c185ea14840018568877f0efc1e0820e92b31e9418b871d0f192256491895912c222522f7cb3d0bde2cfa441c3c11329064e0a281930bc10fae1f588831249210e68d8d1d108a210a126cc5518ae093415246f384161bcc3c9458f8b1e247a4d5c005042126561df89948eb71d6c335496f80fe0ec2041c92907360fa404183a0874726ac1d147698ed225ba4bac6f912e9182e378879f0f191826304860b0415150e62a854318ad28fe4938407007e0a324d9c31f136528f651c857894771bc426049218bfa2482222c445125528e609a8599123a24ac20383a6888b101c22243f187e224a443a891a912324b43ea889088cb261448f88d508c907de48d88d103ed00ee48c8331007600ac06082c6946f2ee42878bb684a7094c5968b348917084c13883e109ba122a51acc6d0e4231aa421cd1b10863472207c40f124d28ce494858d0d9e159e34289d10a71043649488d10c8619043e2810d042105260a482108ac315842b38210946314140a04319861e0c6418989368e9f246c33e874e945f24941f4822904ed11164958453088928b6273866a945724e432288c90c4128a643389b510b9262e49584a9080e08f44c583a88d6f17d44ef86b68993248c26481e89303093c4c04a278e422602476c8ed0d412896361824f0d751f4e34d87d2940f167434d8674940b32ac6568547191e17b24dfc9190d32155c2a8499d85120a2a4b7c6cd0e01256e08a896e92af1cf429c414f829e28121b0c929117e1f144ad899d0b12255a1afc35f06c21a2a448c71d112125d639487b90f1525be10684de928b0cdc4a244758dee1be423a4891917e1dfa1b4c92b08a20da4254470990ea2242382c7090e0a2e2c5c68b8312ea2dd2457c6f910bd1b6e48f88c102a1053e36d814f0db91dfe4968679137e1a023bec09f0cd90dee1bd877e867f0dec3be42fb85f60cfa129c25316951dfe4b7877e894725bc68143558946329c65e435386a622bc1aa8c3e92e30d4c61d469186a630e2251c4a312e10dd666083748d1702ac503440f881e2472287c91b0d22247a031c8bf0d1500d601a850e802b005403149e5823227924adc95b125127e61958337143d209638884e9104925de38a89f88d2f080c4bb42f185e2248a2a5c6970aae152a511c60309d219aa368c2670da1184e30989248227047c089472b8e562092421c3cf1085271e4e389228d4f1a9c492434b86960abc11d825e88f71004102847a8fef1fdc49142478bfe091c33481e486e30b041b84a21840e1a6c20c4a1f8f461e424a7c5fb129d287637c86f70415286e4718680943321e447e43ef87de0fb449b4a17918619ea50ac92d08fe10c2509c5810c3928463678924941f32fc1ba443b925a1fac21d4a0d82b2282e01e802a941302a40498387122d018e3e08062905324b438a88c30bfa20a24fdc71513f5281e0568200940b23f41084a03923612bc3a74a018b0a15e24ffc92d090210d24fec8cf0d5127ee14389f9918627de2fe89a081a3044c10540c981a2258406449df86b20d6c10049b7923e26dc30e41f7923e1a442c689b703ed272e4ef8928929f13a44e5490b86620c3a089c117022617e448543878f460e1a413c0a1014a0802073c6cf104d039648c80e5129e039a2d4c5a90ef9279e37889248c37186c4f389368083010448e49518f461e42261c91901ca254426149f5995627ce4b88cbb0945266e34184be8a232cf42888b3e83232cf40c88b3e81ef03dc2ad891881c7246401f80e28a47245c1ed899b0a4527c634d867493df183c306820a8327064c10849ed8e421e8c3c649eb8d36246225fc4bf137a19b24f4cc9b112f225c1ba49e798aa0aac62b49e58b361b1c35d461b98ae315415489268557)))) (q (q (ReplayFast.packedGroup 6 0xdd2569cad306e9242e04a890a960b25c462643cf879e150a0b8c4f10cfe05c2533c56314cd21563b68854935326a431d4991917e264257dc8d5117e261257ac5f715e721ec28b410f8826147a06cc0d9021d2b96363897e958317dc43d86268683235445f843085bb0b741a04abf904e2bca54ec9dd05f515865608561157d2a2e27784fd0da52a164c784308507247c300867f0505297e1208326944b318c54449c58562271236fc3a507b118364688a9c82172b040858abe8aff1f64306857f0b261b7a4b0c5f712c12716228842e8bc730ac2f149918f9a26424d1c3cd1a45261e64e8cae8bc717145458c410bc51d4e3cf89c513461d4a3f2c7b90f210e8e0998123074509be64e8a5e835711d40d5409d904e159448c8a35122d004e009800f130d00ee04e826f00751ade00b80130d6d046e0d1801302351bb6376811f14491f4e34187d28e17044457a45958fca18042ca43538e160d4a161c2c306a50b1638582c4891b0b0c162430d891a0c3216ec48d05b91cbe542872e95bf2a146444a89950a321a129c25315110c165d88304950f2d2454348f188ba24ac478448b8fce122a541cae5124512d625a8916896312c448b495b8222256a4f2c11513c9005600880148fa32bec49145998e3e2b7a1cfc7d1073d152e2728a82899b152c48c43c98c1a1f442cc84cc85af010416b43c7878e0f241c94b0189ba2c021ccc39912512b3e48c88b1159e24da329c6170ca620fc1104af195822afc57888a093d7027c04a89eb0ce12a365468d1c8c63141431845eb8bc617ac6424b0387260b1a3f8c7f11a3520f641e8d1c932f17dc33a4897993a225a481c997122d126649488730d9e14e2185c79f0f721e4213bc30b04ed050648c8505125623bc481854d02821f1424c86e50b2e1b5c2b54acb8f722b2a27dc4fb0da5269e48c856b134e0532580c6f5157a082a26cc4d908251e563cf86f10f292bfe3dc879095fb03d40744a9b8f462a6a53bca8f14ee14ca545cc6115152bee34d8ae495f3081c339430f89020c3a17fc9b105fd147e31e8b94821f043c49b416b82d61d5a11ac029072608d428f42f9847a0be248ac9150f252bde19a87f295eb045c4c0474d91aa1d32579c20303e12b5646a8620945723c447285bc8ae701cc56a4571923e13c42b885731456247a2dec92d0562294a1e7c21b04990f3668d8d1d098a0f3c1e685bc95e300142b04ad19246271c20c809b0be9257e4af8918931b24b40cd848114a5128e2518d12861f0cac12c830e873f17e45684399873e26341cc4909985a24944938c4105462b0a41dc83b1211050e0a186dc95df312456e4aed95da02544f54aed813e0c22575c79f0de21e32175cca3194a0bac1798936820b041443e4ae9975e0c12573cd1b077e3472572c5f70cfe19c2571cb47150d274e43089d310b92b864c489f48fe70ae43f94adf89d217ea56ecc5f151517ee2fd84fe95ab17ec16447f380da0b6a3f8cad51a3916ce32085b28f0313645b5470d8fe61fc43a6465b89b2132a17acca3194a0bd4386449d8cb61272386c7810e192b6e62f8a8b19051ef63de8a8a852b249c118829b052924c64d88d5712612b666418cfd0b47325c4fa42e185c60b8411885a285f72eac17d487f85c6291c43f49319a26348c2ef893095af24b4304842091bb08dc36242f9948e0e1213bc2f904ed223646e8a8a8ca31e6c4d8888d0ca12b561e683cf041d2b4e6428c9718f62812568c59914011b4603380e4807300e404886d0959f07ec16345958afa165436f4acd8b0e145a533ca67040124864618920861f0ac418b809f061d257e038895e95971e7c3788796919f233c46489389593082c511c50114452b1e49482e78d9e21cc468853882f705ec17385eb158b0a8c6154ac38bc617aa55ec6c312fd2aee2fc85fb04152ae63668800956f257c48c45d1923e23442e846479716191c5c64ab5924616ec302866c916f28744dc46d5916e19ea25ac4b50aaa0e5235fc6d50d7d1fbe15883170fdd1f4e30887d29567246c25d887902dd0e4615883908a07183c2814ab1924616ec3364aaf840e271a554caa9123d289e1588a2695532344553c58d136d2a9648e8403124d2a8e10b8a1c8287050c1ed428389e2234414148dd9882249c4928c2d05462372550c92d08a201dc54fc5f5085d28b63d186dc8a07140c516493d85ea083c177cca305de32923decc41124e30dc624893c8d431ef435049899946329417a89890a4111e627384788aef24a43668576953b1da41d149a7934e154254dca1d15331ee43cb4a938432084242dc85b0cf12a460bd85ea951f328c1758ca4951b20f44208938950324ac540820a896312c436e4a838bf611e2533c38b0a551bf637e849c94c710f421f8936946b1c443dc8a1e8f63299c3d8494d94c62a0c4a642ff94ce0bfa328ca670ca117ae51a85ea8e5f28d439744a5946a12920bdca8314c605ea268ca8314c613421a1ca8314c60d0a125ca83049509fe5418a6304fd0906541824089b3298c26c432394c62a0c191470394c61c0a005ca6300162d745b9448d94ce123224eca6709392a2e51a8c749513298c5ad4a8794c62d62542ca3518ed2a0626e85990dc129fe496843d08861ba253ec56b0a4d18860d9862090f7190443d4a7b8f461e32173ca63146a2a0c62082e69263) (ReplayFast.packedGroup 6 0xe619c8925011606dc1f4806b05420a6c20183510b760f9448f867d0fee246401f841500720ce4492808b036e0fa403583510b760f9448f867d0fee10541c4820707ce0a74150829b07d2246401f835108060cec14086c5149601840418a63030a01fc0bc403987c211cc23f846b0ce62c4c103804b073a00e41c986c505021972025c29d123200fc21e8a6303f622c40258385010a06140c183988097012c04380d28073246401c803f08060e741cd806100ca080203fc07f00f60e62030c9190726083c03084c28673247c33e889b0fee246401f849f012605844c98338893f247c33e87f7123200fc24f85b5093e247c33e87f7036e0d44045856f07cd16d62dd808d0cba03542da4957923200fc20183aa8b6b03b401a439d810a0e74040818380f6060a1f3c919007e23741f3449f8fee0cd448c43398cda16d41278338816b02d424f4085810a01fc0c1489b8fee246401f85bb0662025448f867d0cba226c3fb8919036e16ec198891f0cfa0d4401f808b055e0f9a44dc08d01aa24640768331007e00d2046c89b01191fde2dd891f0cfa265a32ec919007e038c57c82c6816b02d414644158b76105219cc79f0fee1e3432e82070a160cdc19c80ed0069105648f867d082a11fc3364415923e163420181b706a221d433e85db11a210540b0891e882b0f841f489250d9e1e7c25986f10d8210540a281bb032613bc56044159002166c27485d08123081c20a402b812200aa0dbc92910ea24a448f89d1125a181433e81b711a216343ea89570cf127462dd892913a221d448f85f71252247c46887e70b1a0d74495867d02a229224e8c92910ea2b3c48f85f71252247c468858d0cfa100c0a8814502fa0844366868513a2247c4688151028a213413d4acf925221d448f85f71252247c468858d036a169c33e81510325265e34d899694930514249430392521b341814a438ad6148a157c2af160d21b649488750f9621b24c8c71d13210f961f2829f00d528ce119829b0531285e27485d0938323642f7821090db24a42c488370b4d181e0fc886c89ab135430380ca90a3214449248fd8f9e2b920b7c929123e2aa42c688d109de169c0da81928293245c4928a4309762704276816f0b2223f40a440e7924a1ebc07389249177234445d417d923e161c2f0817d0a2d124e49487c50d6215dc249453983261ac2045c08b125a14e437d826d04b61304492497b925a181421048bb925222045194883925a18144618b168d97116c11e8a488a7316ec045892d0a721b2c3f0856c8d97246419a803f059a24aa29cc08b125a184434d86750cfa247a26dc6830ce90fce0ad848307c10de60c4820e824300dc26d40e5925a181450b40b1896605ba046caf901bd022e2dd891f0cfa022c046825b124a112c2fb827108061bec0728379123200fc19a83e70242024c10184c9148201b433b811d01620e4a090c5f70cfa19b208ec11d02421ada1f3c9190712292c103806d156d0de62fb869b0ce90396492879f123e19f449488d10b1a220436588bb15e9022e045891f0cfa11fc07285f68627083c1c28037053103962dd866c8117247c116808b0fce0d4449488d10b1a21d429c408b81ca247c33e822d011616ec48f867d0bee2c9a045c919007e0cd4189837907ce17dc48c8335007e100c2dd867d0712081c045806d156e112c492897b1655022e2018a4b01160a321f3c22d08060f841f5897b124a044c58c438982b619ca189c91f16520b3449540e5923e08b407287e706a224a4468858d10ea14e2072c32b0562247c33e822d080617dc2dd80e5123e19f42fb8b2681cb246401f80e506f20c4c2fb867d02b62ac2189c3f307c20fac1f3897b07122494225890b012a0c4c0898607124229fc374844d159d039648c832b123e24a4594887511a216342e8827b02a21a142788883122e019c07680e486f3100c13d83791649039604a80e496570f840ad8ab0965324a443a88d10b1a159a593c69b0ce90ce642b87f700e60ce2225c91709e2112a509c60114252b261c78ac89633181c5754a4b82be2c6235cc6b91249105609a828a87870f0c20a41fb923222c449b81fb0985257e58d88f28feb24ac2288a4a8413246401f820912bd12263fa848909da148a592c5bb07c2056c25f49bd8c6618d44de46d78a0a0e5c36b88ef0ec92c8e256820a9643113449b4107820e014a303c92513921c7c127850b0c0d2c7e22682fc960719f4528866c91e70dc44798a868be71a6c2f943ab923201f458140139256114400940bb875624aa058c0b101760a3a1d5c12707760eaa4afc919066a257a41ec83d1a3525f601b82a112f92c660ab82008deb249425d88790dea1aaa087cb5f16d2043c48f4b178cf6276433c4b1583c619b2589c67f0cd92c3e5ca830490bb1f9c42e46e1925623bc3e589190d3605043af8a810dc21b9409f8b0e8cc3198442e430d986e0c324e9c39f143a274a588cc630e5d2c3e2cb8835134d2c36283863d123d2c2e496834908a2115a268c91f09a218f42834b0988fe1c744964a1194221aaa583c26911b91fbe13187ee95df011c16d4a77994a0bcc53b4adb849a08642a149dd85f6225e5b489dc8eab249c62082a315dd0c366248ada850b0c34142457d9906225a0b8c91f0c8217e42be861e82a705c448f40cb82a6032c3aa43759956)) (q (ReplayFast.packedGroup 6 0x24a2332c4070d950476007811c8be717cc48c463992fa249a31ac9c51259188634d8960874704dc1d1409d8d16027230cc7131579182600786b6833f0d9c0cf896c8bf724b435289cf0cf1089612b822480bf0ae40d2809700bd126639984988b9726a431c439b856e0e6a069c20701a512fe25f89228a071c5c28145c98e2e288a08dc00f0235160e08a86ec89c3286c496401d803a006407244d789e6230c2fe88fa89071f7c24187dc86c322243fc42ff925233e417f435f838e246a0c1c4e103050c1e07b820e845f050c31041c78df21bdc0e389230b761a220e3c09f122e1e2431a86f90dee071c1af8919124e1bc44928307123e17ec3468a1d042e160434589b7045e2344494435f8152248c2dd8b03123d097e5818922845f08dc12f41c78dee1be426b81c70fce1bdc31a8789015a02ac0548919045e0d841af834d125221d4432820d09310d8604f80a912321e1431a80ab015a071c3c48361125623921b0c7e70dee1be41b088751252277c3438609123d0d8648b85230fce0d844ef86870c12247a26bc9230b762c0c48f4361925615542a98360845f027c48b87850c6a148c05489190aae156405580ad038e1f9c3c4884f0b060d344ef892b111622242e484d7045e186448f4583909e027c48b87850c6a148c05489190aaa154c05580ad038e1f9c49485830f8224ac3e2851f123d172637b86f90d0e182448f45298a52249a2c1c7890df21bdc0e389290fce160c460891e8b0719e4304891e8a530be411e8296838f1f9c31a87850f1224b42948923013e02b405580a90f82277c2b18919125624a443a89170a4615542a987c50b0624a443a85570aaa15642a9888b111214f424981c70b91160e43285830b4d172646589388b0717242e586dc8a531bdc37c85bb0a522c0c48f4529925a1f9c31a87850f12027c05680ab0152245c29187c113be24642a98555125624a43e288750d2e1994294866b143a160c2d346978b76027c48b86f70df2136c528891e8d270a34145808f00f21a2a244c489122d18d631a89230df21bdc2dd8b03123d1a2649184bf13de1a0c57689168cf724ac3fe84a88c6b027c48b84f1123d177643a8492845f1a4c3544227844e08ba0b9c14502e5173649583b112d60eb227fc91b041a21e427f45938c0a2304352410584da249a07fc87d020a03fc2b4457b9236247c2c685fd0a1e16bc0a2887a89ff16044aa429b825a080213ec5930af5016e14d827d04ea1bec12e83f107b613fa027c05b009e06e2012c17f004a0a2a1edc3db10c116d64938407007e0f9c51f453f917e074a295c91f0c0a247c2c6867d0db5147e2c688c10d61089611c82248a1b24b4158898c859b249c19582cc8a13096c49344ff92561f04119844489ef18fc2fb87c689eb16ec34444c3942e247a260c01700220e2c22a82da896f221447f432d866e0cb43c74309840e080c491861106110e9e4b783a6893f23c4473842e8933185427f4483922e1ea425b40839256020c10741fb83f60bea239ccad13e511ae400823f077a145222ec60512f1116634d893a882b04d431a417382a205cc10843eb924e103c144828d07cf260c14743e588b20f6e4eb885e873b24b422887c108650e6e1b5852a8733287452c438f840211241c4c96714150de65b48b850bb90cee37889048673247c3468aa68647245c27887a307b50b1e2b787da8313062448e42bb8fda082a152c927047a0cac51f806d11710a06195826b847a291a0fdc08905822cd45718b6b0646147c48f41d3925a1c7433c41cd90ea217a0dbca771945063e48c80ed0da106165468d1a830713dc33541578fce0d2424c4149923e13a455440e5967a2cfc48e818f06f1034e039853f01bd02d60d88210810f246401f8697066a0b1a042c92d11c6265201cc03904b6249448f80850fce25ec1a8835d011624aa042c91f010a02d401c825b04da249437d879f010e1e3205ac92d0e3a220a048c5cd0b961aaa045c8bb1251021e01c826d0e3e1c6c2dc871d0e42096c492891f0446112c33e826b04e21bec20185f702c2090c25f89970cea0cdc23f85f5142a24641048207039a10bc46a803f01262adc0f888f111d20eac04880731152001431a821105762162042c03904da096c49286fb098224b401c825b124a09b43cf86fb0f1a24ac48f867d0072100c388871b0e3e16e40098451047a19dc57b8997123101ae4928881142100e601c891f00d61f9c4bd406b807224b448f806b0e3a220a035c039125a247c46186050cfa06dc045840312560584035892b007224b448f86050cfa06dc2018823010a247c05e4085923200fc34b8335156e01cc38e80e510ae117405d808501260254286850880d724941f485bb07c22ad458a8483161219ec0e9885b08ba29ec3c682430176245c3d2833700d60e140678a410179021648c892b009a0b1c0778393010715a411983b080ff0cac01b803d059e21fa01cc039123e17da032c2ad054901861c78b0080971c4454c4039836e01843fb8919123e19f401c8093156100e62dd8039123e19f43fb8919007e012c3fb83351231012e046865d01aa012c4ab4061922e1a0c27a85bb122e1e8c1a884030cda11fc1f083eb07d2279c0a4404b807e100c05a40398072057c0ab838a8073247c33e81b706a2100c19c892507d216ec01c8b151655) (q (ReplayFast.packedGroup 6 0x1ee410d8133024a040c282869b0272049449488370f9617ec1ab88ef0b2e2874319813d0c92119c32681c110d6169a081c92b0472101c145813504861bec37886f905260b5c492872713de0e1426387e50b96040c1be851b038219242ba409d923a04b4203828a8093012448b8332809304bc27689250722249c042834d1252078c0ec815300920d34494809d1182247a04ec729069a24a43ea89a480930f640248449146a1e8c04e8919067a08e451f891c82a7085c48f81530faa1ca446089a482a7247c49683d908a61c8421b88d514f60f740a9412f8722249c042834d1252078c0ef81d903ae02b409783910a560d3449481df0faa246c43a85bb0d06162420485950bc104be496845d025e067c2c78999123621d42dd817f0a0217822cac5e91285117636f892c87230d34494892b0f960e44471872908ba247a1c8c595123228d4496808503c607641c84595869a24a449580a90f461c4450489d5027a1be448f859511a213c45288a1d0eb6267a295c9270d0e2472280c5e91235050648c869b028104864938385080e048429544fb80f20a2a276c6f10a01128627684fa804b103c0124085810a247a218c041081e0a2a114c6af135e1aca0c1cc35086104f63c789cd0f1902160428605125a180c300865f0cd20d34494818306da0dac34588270aca246448b87b90279060e1a689291236021430186010fce287453a413d9406278a042c7e7069a24a40c189170136027c0498097123202142a987c1125608a409e8183122e024c4128918827b246c3a788750ff2219450e8a01101204f21a7c6f110e60f6a114c9190f7217042e1882513c502162b187e7125a02143948228830719fc3f3834d1252077c0eb85530b92189c25083370f72246404980a50142158c1a78183026a18aa0c1c783139a24ac4638a1d09ca214c0c181430ec61d8434944a189420e1a349c7c50dc518ae495892909b627844e9462786ce0d9441389190c4117262dd891a873f17041cf44a18152246431080a9123212842e086968b0b20b448c413d925223442e485a70d5e16143638ac90b3a04f442f45fb91d61a7c44586a08aef24a44688577149a169a2b6c0410d25154e2fd892c89b7103c4ce44318eaa320a1a6c34d0bee247a1a6c4db06990d3e05081df03ae0d3c20782890aa50d3648c80a5086202844ef834d12561f9c2b64553851601e44138099011e0a3226dc4310aa624b41ac835b0aca245c48d85bb09b61a6a04cc099004608022a9c4310fce247c225809b012e277c4bd444b923e1c74461822e886307640f1844b0df6189c48c80930152247c48b867f0f4626e438584f10f1a240c390871b086223542fb85528c4f246c48f80bc889f1ebc227461d923200cc530460f8cf208422d7c8790ff914063d48501139a1e3a2d6c92d03c607641998451122e27b421743fb87d20fea280c6f10c55130e1f4890081030fa420183e080f7020403d817e89431394395444b8942130c492891f0896246a261c91f03c6128448b81d90986140448c891d0cfe1e8c27881430bee240c19180a1014a249c27887a3037e1b2c10b891b125612bc1278ad5124226122a9c61d1166246a03bc92b00ee0dfc44f44fb8aa61db427d45019236247c05e44f39426247a261c91b125a1c742618919123a1b2c4958883123d130e2508917125a1f4a24dc889093512860498919123e02f448d43dd8c062872180c6f906010d5e280869b11de183c0b6431b923e19f426142f78df61b2a0f8c1f503e108a61ab892a838b0bdc3d2878c8387142c3c741bf93be08041c581bb845223720cac45107b905ae22884a081cf17f449286f1124a1e7c460871d124a039c48b87570efa1b3c2c687d5100220ac50886b9037606fc0ca821109de05aa0dfc6cf118216343ea88010e3a189c2798917038a16b40df81c306361e522d6c5af11bd071646082230d9e16343ea880103761c7431384ef042221240e2893911821f542c686cf100206ec2d682108efb1f5445a88e08eaf28ec04f89230cfa16ec3be4627838a1d5c31381c903860fda035c4b300d5213e49487cb1395211e22c8aaf127516ce2c385b2872f21ec1cb8a8b0421202e27786d28c331f8c30c47fd8de21fe21c4c4fd0eda1d920c0c09b005a0e220bfc91d02fe254c0c047f98b760f6a3fbc7f9041a1fdc37c83da8ff31f8c37b88668fef083426e88648fbf2bac6208c2d14ad1f7648c85050f721a6c2a647db91b22a4c07247c78c2227c23bcc477163d1cce37b86f915ad0f1e1e388b08ddb066c370c91f16be225a2fdc7d50bf5191646886450ef2211c11046dd923624a42c68875036a083429c46db8e221e522fdc8c10bf51b4601980e88cc7235445186e8880324b42fa866287eb0fd420089368d97249c19a823d147d1b16684880b1a1506d6494858d10ea06d2295c947041d11a6491896708d1064e295858d0326147a343c0391235138647184e113761a1a331c92d150a10d22edc283049d16e648d85b90bb508be48b87a30cfe13c41178662859b110c5904105820a0b3235bc137026624442b08918834f069c37046a584a62c6c13942bb8a160aea0b7c16f12351a5e3888a9a8d131844503427d822e09f21c4c011071109fe33f891e83f709fc0fd417d82fa246a33cc851123519ae3888aca89ff047c27f451f8a3e) (ReplayFast.packedGroup 6 0x10bc51386f90dee29bc0d3892c828306740248333122e0d344948085066e077c0e881d703c60504011891d045e1f5448c81ed05361cc41af891e853708f44b1867b008a0a6a0a0c19d009208f41a68929010a0cdc48e84070faa112c02284a9025a0504100444b869a24a447884510b26247a119c92b04660ee42e643fb8b321e8c1cc43eb8e1e310462643df866a01c411b84c0864f022419343dd81da019c07542fb92462e8c37682fa87b32cd45714229845224a21cac6f912b50df642f83db06d10d5e39082b10f190d0651689168637159c49442f792521f3c44341ed8bfe18440f64293924a12ec50c428392461a6c33840139256101c009414f924a1bc448d892510f2053a13bc25b07f509165c18b988133249c11e8451008a0262117c92b123a02a4199891703430bdc4dc414f922e24943d484bb156619e40a7419d92560684495819d124e101c48e41a1869a24a405280a10f8222420cec08500920ccc1a689290fce245c495819d11e229a422883df125a230448f419d9256249c11e8337008a067448c814c833b24b404cc3670f820264010c0210519053648d87d282830084455411986be2462055c5ef0fb5021648d80ab069a24a404287cd123a249c08c81c7007229d208cc34d1252053448e80ab010a246c49387cd007208bc40b8292810b021448b809312320d3449480ab029a068412281e3069a05340558085122e027c0ec809b034224a43e5892d08aa046413b843511aa247c48d8a75033a0502122c91b0f960c0c1228a7482330464088834d1252247c528831b123509161e4881d102e091450e41a1924e1a1c48e41838f4602b62788526810b0d3449480ab015a027c0548919069a24a405587cb123e234404240ad85160e7c48f40ab815607640f1892b0666245c0568183015224643e9891a830707640f1892b0666245c05580ad066606b448b40ad925a18d4228842f0f461c843c840ab92560ccc1a6892903061f9c4958333122e24740a6823f03be075c0d0892b015602b43e0834d112224a20d0c1a106ae06741af891e8343246405083910a261e2c0d0859d117a0cf20c1c92d06ce0d943458282829b0d040a6892b03061f9c1a689290c220e540a6892b03060d34494837d015a02ac3e08890872b246405280a10f8214fa1c8c6fb0d950df61a08333122e0d5c37b891f06bf19fc34484e509310d5e289878b0e621674310891e86830534495833303060d34494892d06ce0d943458283922e0a0c145433d923a249c19a803f051a13ec04c414d869a24a40a68919012602a448b891f073e0a2a16bc6e707d50a2e12187a30df2093c3c8427784862a8c1c5414d869a24a40a6824306ae247a0cfca75079228720a9c721143d053619e81d705ae24b4445834d1252060c3f38277015202ac05687c1013e245c0ef8153029a20d43718135033e13342a78559123e19144358576829b1a6c207809f122e02a40ef81d70ad60534145807908610cf60c180ab05ae24b40568563069a24a43f38303123509de19e809f05ae24b40c181d9056223c44ff88d50fce0d3448f8085922e19fc24189290f46240c2788323101e050c1b187c5010a15dc11683f104ed0cf61a6833d122e24a41218a1f0df20a0c127433d83060cf4402834086af16641cf8a1c86831f9c1a68929123621d42d3858d123d0cf61a6892903061f9c04d82d7125a025c2b1891b060721d423642d783061f9c1a6891b0b76064a149c87509290a2e49381df03ae02ac054832b117215b42a7422f917e1c742438548835b1c740d64183830624720d6c7a30f2105ae0b5892c8307060c493891f069a24a40f181d915f61a1c12186f70df229443d681a7125606b40498919045e045c0a0891a845f28742cc41ad923e245c2ed822e834f0d3449481d903c62bec48f833308a208bc2258721085d064e494891f1182246c43a81b50cfa064a063c0c70625060e04f80a9122e24641af87a30f2e1c7c38d859d0c42247a0b6c71f08f105062ce89290f9621d42c68a7510ca22bc3588a1d10122944463413d89c224b2081cc4112e231343878941094a2a2464d87710b521e6c6578a0f1362344c69185df08820b7424e84bd1a3e343c67e89f31956060c64b40858922246a024c34d020601240498917027a0a0c494404983b2078c1a68929010a01240a089170665050638881410515040e0248085069a24a40f181d9013e02a408189170516050657d87688207040c054891903b2078c04287190e2a10bc24f81ad069a24a41a0869b013e245c02481df03ae249c0a081e3010a076438a863482830a4c02089ad12561f2c38989190d36245c28184310282069c3af85310cc205b45404293925224ac3e589a70606246a0d6c135035a18c20e0c68303810a2e48c856b0fb907062dd8674833f24ac21887cb0dc905b61ca813b0b09040e2fb891e8093249c1a689290206245c0248919015215fc09e41538b2e24ac41b87cb0dc504f63d18503143a04f2097c03f013901260a981d903c602140248103122e141434d8a35025e05b4308863482a724ac024850511de165c22c891e825f040c48b81d903c6021451a88e70c69040e024834d03c6077c0ec81d70136027c049809712321ee43ee85f31252040c0208505013a24ac4778597108e247a081c2010afe247400080410d36))))) (q (q (q (ReplayFast.packedGroup 6 0x263c1d644c7880e11e2261c88b11d913064918093118912f6203803f066228ca135c45104d512ae2a189250546249a126c24d124d0fae1f983ea8943297c32d449f88960fce6208c4884030604100434584da100c1f941e78a1e19f40f3425d924a142c12e820a820304041a2449d925a1154286429d924e0a741928296862f1e9418b878c8933246407786d08523093c29e407d881e01f414842f78df6096417b408981122a1c5968326892b247c527863c892317ac64b448794a610bc49487e70b55120e0be815108fb08443e28ab888f3247401f820300f911b658d824088cf2204456406b80d624920bbc68302ed0b4601f82d088bf1b3c3cf86c08673247c27888d10671117649284bb0f52195222ccb7f161d0f461e8892a848309045438b2d14bd00863818020889f002c1848705048a116202dc05b1249112e6328a888827319456f43eb98ca1cba1b8cc6315bd0d7e4b883ea868725c462743338d220faa129c25316d90c261298b6e8017094c0054305929a104a173c94d09950b0e4a68b6a811302241b842c181120b02120c24106e1021e440808680f725a4493807b025a22e2040c25b010109f61a384c2837f11240df42658e3a248203cc0791259076612c81d884bb113c49241bb84ae06ea0a9c2b102a5060612e8180823f047c13e42338666248a064c0c9122d07b627e81ec834f1c940d340dd840e01cc06e855083131bbc30c4117822e13fa08ec71311f9043e0aa811c81f3163417340878b1a1f1436788d11001011623e87ee806b1a9407c8ba3021e03e40438ba30d4a00d4555824112be01145b782c315d22d7c1bc410f86860b0c574824516be2db201ac923123a07f40ad8ba30d4a0d7c04982c316be2ba45b6837912be249c12d803481f3021c48d891d0072249a043c91b0d4a021c54b808912be011408780f9165a021c54b8189122229c455680bc831303e42dd867d12321f1a087c44b06a6043c18240f98d4a021c54b808912be2dbc0228ba305862ba45af8378810f246c35280870b762e8c119836f185a021c2dd80f90de216fc2db868d09760622119caab0482257c0228b6f05862ba45af837883131ea422f87970a6e060a07ccba30d4a2ab41af82410586257c5748b6f16be0de2043c6a5010e2e8c119836f185a1bc40c4836f185a21e443084e310be0f6c3f589a11256152c10587ed124e096407c4233955a09044af804516de0b0c5748b5f06f106261b78c2d10f20f6c495836f185a28ec43c886110be1fac0c4840f008205e20c4c7ed0e4505e6493825900f5021e310836f185a1a94556824112be011404386a5155a09044af8b6f16be0de2043c35315d20c145d082650fc2247443c84bb0d1a246418487e70faa249c49589291232024c556824112be247401f8407010e05e411986e082f3246448e8393024e05e40c4859080431c14010445995d20b0a010c0210585099643c86f110bd029e13280a688a70904160444b96de2dac314436f86de2c6c13982530016247c5af8b6d0e0a0b141bc88f304822ab448d80bc87a304c44c5424596ea18f412243c98c8612821b7cb1b04e6094c5d1836f09190e7e496871d034e10ec45b436f80161c145af8b6c808b002c5b78704806b249c1208aab123a00fc19a804500690d7e005835f0e090dae491869b15050d7e5af8b6c86872dd400587070e0a18f45b08b6c85db096413685af12490a96495892700260a9212ac2ed04a90cf61a18b0c85ff33e43b585a913d20bfa199c67d15690bde27a8924859721bc32c429b8d2a13da149c5f1140909e649488d105ed08e6158819484532a7c49641ed89de190c3b686d283c724b4143842083bf247c2778aa883b30c5c48541d7880e01ea0e8c92b047211120a0c9230b7605020d3c61508f106762f685f108e5064e131847d07c1053612d815b010105064cd8922825f24b44bd89d914d5044648d81150222220425985b881f3103c020807a81b701bc26b81b88167328c3bb8ca4815f246c43a8278811f24943d78292810b310449383eb0e5a2b14348407b924e0cac165407991b61b52022c089152a09041ee8aaa80430de4574400f923e011433f800f12560d344948021024a04a41cf87a309e2050c04f809312320fec2558a7c80430d344948a73069a24a4007892b0f96078c0ec802100f202141a6892903c607640108079008a19fc09b84eb00f6246a042c7c504521ac42c586cd042101ee2c68ac080f323544608984808b245c0498919123602f448f4021923a246c2dd8021125a01141b5836d0aca209c48b89190c42247a022c1e3069a24a4007892b10ea16ec1e487e703be07640e881d70ff2219450e840f042a011405e891e808b246419e84db011e01e455f4023881a2c7a010c00f069a24ac4c88928801f24740f181d9001e00441998917004202a448c814c8043078c0ec800f00220ccc48b8023001e0082011c1a1123100860f181d900220ccc48b814c8023005c008892d06ca0e32007c049066608f41a68929010a0cdc0ef81d903ae078c0a0891d080e04bc0c9892d08a20114010800f025a0d9c08d817f0766261431a85ad00f620e407c80db015e1bec059829706de02fc1e84021866e0804011802083270d340a089290f9a246c2dd8192825f2474097882682830ccc0f181d9033a0504496891708a2) (ReplayFast.packedGroup 6 0x24b20cfc4c7123906061a3827681cf21d4073417d82ee0c12006c00d030104fe09f892682ef0224161414b90f2052a0a7cd570c7a2dd4005870706120914162872d094a0bfc5128a57029e2d7c5b440839256101c04140df91de037a0b0c94f1439057e3ff81b8822324ac1b281d081ab003c0bb83d102be246c43a85bb124e03543e587f9069e22bc37b8925061e097a06ac91b001e0f440af80d5033e17da06ac9271256101c0bb891b0b76163433e800f07a2057c2fb89eb017a253c48c817d066200fc32e808d01aa044449281d9097a0afc15e83ab12ce0a4a088c91b0b7604443788160833f16ec33e8a6482fb246c12c82f7124a04442cd41778d0e249a0a8c6cd10961a120a2c14502a205f4108415f82ee003c3888aea805700fc0af8271005505de0bb891b001e067c0f88924833f24ac3e5894f033d0a4e48d85bb0cfa17dc33641f1923602f427b891882ef249c01c891a829f2dd431e845881df33e44948d57190a32746578a0f13621ec467e89f318f60a4a007c91b001e00e449340ed828a120a069c335007e0f7205fc06d05a101f63788925029a249a02cca97011100ce09684a880530b4448c400f805201f4496892705e201642fb892b08a208f4203800f123616ec33e80bd1232133401f833504060f741c880ef01d224a443a81cd06fa1f9c093827b041e02fc1474029922e246c03e892705e20164019892910ea24b44958451047a101c009800f0b7619f405e8919099a00fc19a83910fe6289c1be82e3024e053c0148449053100ce496892b08a2262c2678127122e003c33e80bd064613340198306816b249443c84ad0169016648d805910ea1fe437b85bb0f9622bc528867d0b1a23440a2848280b301f4496805905e2249c48d80d281c306040df40d3925216bc492800f022602f448c84cd007e0cd410180ed01e203cc55b807300da06040df832f02aa043c0d18a1d07260e140f887f9046208ac1f8828f081a0fe41e38a630741016649382f1123601f448b85bb0c42246400780590226038448b85bb0c4224640078059066a00fc069869d099a044c2fb867d125a0ac424082ed0f7e1e9419184f1065e05dc50e84dd01f60ffc2b840e1866a00fc06980e1065e2872196c88d15b10be646c85ef06b10bc648d85f70cfa2ac20edcc8f03b508ce19b832b0485075e03f81d683b718940d08c9a83a7323c3b78c9b18f602520d0c3f3082506663fa831282331fd417c40fb8b7621dc1ed4033923200cc07d81da81c3245c27887a302ee260203ec0e11256246c33e892703321f4c08c8919007e0bc403e84f71249066649581a1017a245c461892b047a101c33e8605123200fc19a82f1156e019c119800f093215a41f48198834324a443a80e709ee02f448c419983a629ac3f3832c8233230c27887a30e3a06840cc811887d324ac1a4827a87cf141c61b875482f3249c2038178849b048c09284aa8033006400d824c85e3081c17840e992560d2426780e887a324b4302855285e3080c178438f88be24921acc9ab01c90d3661585e30b8a104a06fc0df01a60942074c9190b7613ac230839303b603a41038672869723a404341d7924e24ac22882b103ae0cac009823d15de22e2196c8f10a290c5650783119aae1942164c927066e0f9c45542a589d21c5c483426391f21532130c929123616ec43a858d036a14e20ebc1d7124d08be48d8b1b11b2128203ac0750235076e48c8203069a03a20c9c4d90929037e47787fa814724a43e585dc808b01142fb404792320cc445c80a3008e037a024c0490cd90586439859b10bd020e05d8082827f2c14225412f949e191a07ec7811539025661a809481ef24ac22d83d081c31c7449040ad88a20d2437440a79232019c07b80e0812b0d0c24f407d897624643d78823015a025457e4045840e246c022813f0d36249c33f8ab1001e1bdc48c82d1072201cc49582c901a1013608781be808b1a6c33f891b15621e8c278820700822464196812f1232246c103867f0082011448d84f10cfe1742022c92909d613ec103891b008a289c3d18919065a19fc55884f1008213ac07480df01a60134270806d059204ec1b1819300fa12040ed89b91302044c4958263161501f6270813b00da03f403e896700020d2c130407d89c20d8c09d8a270f460cb402080fd00fa0994152407d814e058449584dd145213d403e412f925a04bc11780e901be1384231813b03c5098e46a84f284c30344495419386b20d6c1c7892682c311441a5822881fb289c278867f14f6260408984f3125611443314045923213c433f804109fa13ac27d867f156211fc0b08a270f462464196804106a20fa427580e901be1384036813b008a0fa41a889b9154a064a022ca7f008a085c089826114f101164c0804504c61efc0c9832306220c5407e83f489fb174449444fb81d2249425d84e18f4619fc270890289ef249c11e83350b6913d612c892689db1a7434a88ce89d70d3455844e38f8a20021d0c92913be0e82270c0f50305112e512893f0895135e61b8c410f7a31246418413193a1dc419f8caf1962151c6478c96899f24ac1a48518811f246c047860e815b19fc056408186a20202266c919040613220f8c46f03e1132e2d985e9099d09f6103869b03c9099e133815f04f90eb66428ac30f3e30b21d4c92b0752)) (q (ReplayFast.packedGroup 6 0x1b6492891b10f21b2428788a90422032c0a586c30419018609a8846808f07841a3403b80620322015c97513f500a609a840f075d008e0248ba31246246455689110126080c229891b163609041848927007e011c24c82090992034c0148b75048a113c31e811304ca2ba404e8925185621e43cf86f101160ccc3f8802308fe12041ed8d2b196e16fc2b7824f08321e5428780c516be2a5c5b482e7153a141c61a85e306860fac0438cf900561bc443c83db0ade16fc1118265022601cc48c88ef031201843d987b715760a943f38361145218fc20a84da8057323c0e981db0b52283c07d82bf19fa07c414281d90bbe348c52e8d09033e31ec07140238092246448d8047013a249404589271246024c1328203005201b426480f101e6008c0cc80df0832030401d84030cee0d441f0802b11ee0e2c53f403b8092246448d8047124e082404e8923012624943cf86f10406037c20c850f138e17fc194803b124a21e42c688d10f9620ac0ef847c807733e46158ba3155a2c6c1208b5f16d22a7461a863d16ea244426480c5152e0b9c28385e308a60c241228ae906860d3401d8cb7089e0ccc1f580d30932022c3f8826501ea34ac0938d2b0c7a2ab448c891105ce141c49286f10f3e30ac13285470e2207b4076876b079e33e42d48c41158603ba093cc8f03a6076c507837b02c20afc0f882dd03b2177c6918a5d1a12101c1a48569047a11441d98c7b024e038a043c9250f9620ac0ef808681c7320c49e85a281bf01245d18aad08a6246458d8241124e08242278309048a2ba404e8c2b0666248c049820316be2da454e8c3506860fac0cc802301a6126448d8047124a022c3f886f10f3e0994014806d099203c419a803f02b605644b38d2b13be0e2c000823714fe030c67c80e3124e012449189190126080c014806d12ce08dc0cc81590716246c023809d124a022c4ef80230de21e7c1048265099203c419a80f3007e0b64388842f0dd217fc46a8a6301be0fe4253828f05562162071cc8f03a6038c11b88b906320fe414640e3996e16a462080e3066a00fc203856908a20ecc14781270469038e684879b05e207c412682dd03b2177c6918a5d141e31ec22582f50d69030e49288d10f9601ac4158abb0695027648c89270092248c0498203005201b4023891b001a038c23f82270832143c13c804917462ab4229891916360904184892704120914574844f1246080c049891b008e00a4036800d01c611fc113841916be2da454e835f0c7a2dd448884c9018a2a5c1738507186e0d0c1f580c10186143c2378477061e32dc151826501e2034c24c80f3007e06fc3f889df021e24f41c28393045608c416b809d10ea05243fb409d99f231ec512876b0b52095423f8d2b196e21e43fb871f013a1e5468482a50f36323c176425584ea0fb41f783c704a909e6494858d11a221d43e581df029209e436e42a585b20b4c3ae843311aa0a92113c15512ce06fc11b892905ae1f2c16340e38092248c493800d1232024c101802900da011c48d8199037e08044948001046e163446888750f960b5c18d822d07360b1c4328419048e143c0714199924605540d189c6831f1e8434789fc82af21e437883e481db249446887cb0d9e20ac42a808681c7246c0a4820d01d9011e0cc8925124e24ac20380491232246c4918203012621e424c80d3031e24a42c688d10d9e055c34283bf04f500ee0d18919007e080c049833100760e9402380e30186242a0ccc9270092248c006892b080e24641018093066a034c014823d002601b41c582010f821124113819886fb28dc07d43598e8a202a076c91b0b1a23443e5887501d90bc65828c3503a631242d48add0f36076c17843558a0e12444fa43298c822b32182c22b04e90bde1a482d188660e0c28a40f39232024c19480f301c509c650e870883a309045b48b75153a18f417383e682c333e416840fb99f209c449440499236012401c89268093246c02480bc81d3233c329893881ab33e4494892b1a16123c17b4049801e20a449382090091023644683048093035448c8927007e246c2dd867d001e17dc47781130092058407d87f910de03a412183370f661edc046863f00e626f431b81d109da0f5c30b82211012200c51440e99236035433e89270b5e24942dd830f097d0356493892b080e03544948919007e246c33e85f701d1063e495840712320fa419a818f0ad107fe0ff88f907a50af667c82990bda16a423982d084e30af447a85df03b209c414242d992320cd416c8ab684df09bc0ec434f83b20a12182cc8306090d1e0ec82dc860b0a6464b85a905360c12197c10f04010c5601782a104e90c1e58d8240860b1e6c507893081d324ac22880e885a333f416842ff8eb21ad42d4831485e307c450782f105b90bde15f893085db07c435a82ed05090bc644781d885db29540ec42d199f224a415e88f50bbe076416e827188821e9c15f848f1a11097e14c8c970b520a4c3cd8a0f04e229741428d230bbe097a162ccab06a90b0e3118d20857f26c43ce42bd9362345214dcc9d19610a6664d876e8527326c658400b80161c1a13bc7030e0d09c66aa86ea84bf355437e41f19aae1baa0f0cd570dfd07666ab86fc837b1e2c0de878c816b16fc05a414b829624920e8c1e1053501d603a892c82a3054449440ad815a) (q (ReplayFast.packedGroup 6 0x22645af8b1b05d60c94129824515d20d4c02e83b5047a101c22882b1121a01fc11c80d9051d017665b860b0f1a249461687a309ee040c54b805c80870034495840704f608f40098451088e0ed407f81bf012e017c041802f019a032444c8043064a0b6a032c92913961b1c384405d955605f4527402d8262114415c80db00b900464958049124600b409889270cce004c07b836901ea24a4492800d07160042016c049124600b415c82b7124e004c10089250de21e7c1ab402d8092074c5ba863d0016008c2cc8c7b005224ac2288ba3124600b43f3842f08ae11fc240847708de23546958cb700ca24a467c843d16be094c1228ae906a6249c20383690fea09ec09a83bd076a03fc1bb837f002a21e437880df0f3e323c3c6871b041a21846208085094a02541118ca513120bac39c85b3000e05c42f385330396070a04ac7590b52035450786b5027e2a745b48075152e13c4346833b097626dc0c185810a620aea03acb1b011101963f3892b08a221d43ec87d7143a08342058243124e0cdc3dc823d0fea09ec523887f006e0b241478065071d00b60118599005224ac2288049124600444948a53161610f421f847f090211dc493840707d203fc1bb837f002a1bc43cf89350e361e3200ac92b080e0fa41da8451069202ec0098925044a080402f8083070a00dc062802f00a6062c4d9401180461664014892b08a20124491858d11a221d4008847f012a005417b892a802b2b1c04385a713962494106870904e208b420486fb042e17e449386390af2005409a802d0401004643a88d10b1a0124491801100ea294c0b58565010e169c0da827103d608342fc8172812b08f44934077924615940f3816e805b00b41d4406d840a0bf2016c05f077d00a60248923034a068c4958451004600a44948349015a249c203823d09521fd41f48051124a00b4453860b0cd601fc03d402d8092248c0148929124e014449286f10f3e0d5c62080491256249c0148929069208f4203844707d20ed401181d3124601444b989250de200b403b8cb718f61e7c0cd859910f20ef422887f5095204d405681a503461ba446a837f06ee1e34388871b191e0834036848b14cd01b6695806d0982033c55581d50466025443f85b3006e140420b409598562494494892b15b60f04183814e811f1c44185406d8bfe066c4748c7b124a1e7c43c8c2b12e6143c03688a9011e052c58d871101f22b6c54b8089191e053a03bc923034a068c4b98451013e0ac419588b91022101418c402d9246066c5af8253048a18f45ba827717462ba41a98c2b066624a44958c7b094a24943cf8879080e0fa41de834908a212a409a87f519f206940d185ff02b605644b381651a562c6c1c5839d00ee2cb459e88d504d20f6417d8095188200b419489db0b66174c355873d0f1900b6495848f1a162b6c1e0802c81af0f8c47b8321063102d6125865a815b00a44948049124617fc0118599015a26d42db820d143a249c02889250f3e160c3618091028e1ae435581af0b9e2bca056c0491246008c2cc892b005224a41a481a30bfe11444938407047a12a43fa83e9026a106c50e8051124a1e7c056871d118627dc0eb878c815b008c02489230b32249c2ff892b005224a41a48451095204d420d8a1d00a2249443c879f080e0fa41de81a3015a248c49288790b3217fc09a841b143a24ba056c0ad11aa1074474806b019e07542b2800104160aec05a8041099502b601489291256012449189730046166449385ff0692114425481350836287402889250f3e0d5c05640cf887e24ac20383e9076a0d2411e844708a212a44918811083208140ba8607064a0a3c15382a901ae0364041845d019e0b92035c9250f3e21e428788a902961352028c1a503460382016c76b124625cc65b85a90f3607c416e81d90bbe348c52e8a0f0d6a261c6478c83146a2b7454b8c4901120bec61a4029804600a42df802d0b32166a016c0290b6e16fc43a858d12561144011859911a2093c1068a1d010e1b1c4f2834908d500a60248923034625cc2ff892b08a2008c014859911a223a402887e70fae1f543ec859b01e6084c426838b005901460248923034a068c495805106ca03d44928201124d01462ff88d111d2008c2cc802910ea16344958451124e101c11e827b147a0ef4426808701e500b644f8228805321d40248923034a068c014842d0856039c3ea851f124e06ec100402991a2012449180230b3221d42c681a312e617fc495845100521f9c3eb87d90b3603cc109838b045208ec44f82d102a21a1443d822d0c3e2a843a58a1d00d6095c49340298bfe248c474833910ea06940d189731256114423385a71002249426786cd0d8e051401483bb07060ed41db80ad056e0e2c2b2896715a2084c016820b023e0844001820f00a20c7418f8606805324ac1a489730bfe114444f85f50426099c1058865005215e20a2c50f028907b6641826f05b9074e58d8272833f14ec2a0863a830f2c6c04441738a1e05ca0a4c4f904c5049e69585de81f33294290873913b503d63f3834901f224a2079ca1d164503c61fc80ef830e0f0a076c113143a083459140e38b2e09442ff884681bf12043dc86da8197342404640c5862a2492046cc2d012a0232060c15b02ba0f6a04ec6990d4624e2043c9290fae221a023c5b1008d) (ReplayFast.packedGroup 6 0x13bc0248ba303a6249c0288b5f04a6091457482a3188207ac2878c7b1636020c09f8a25153a295c5b48c2d01121e7c3618753152e05a425d8526810701240e9892700a2248c0068b5f04a6091431e8b7500162e8c5748353010a31ec25280230022010c3f1871b0226166450e86bf042201b464784f900c233e4290805d1a120c3c65b8115005234ac17f8d1b1a3a20f4420839914521e643d083d5100a202404e864a80db1c6c3dc88ef0db20e22030c7e30e36044c2cc8a1d0092248c2c688d110ea1b1c4f28801101a201c4098015108d010e00880230b32010c0898a1d124a21e410683da80b331ec24f401999f20bfc35a83cd141e007400c81610cb62b741aa40438092248c493830f196e0144011859900220344109805d1a1208340898a1d0052310469581d30c7a2dd40058ba316be094c1228ae906a6021402c8093012e2aac0df89df02aa06644c2820503f231ec21f843d094a252403680610266131402187cb0399010e67c809b191e0bfc2d08a8f01660bd417583ef006e00bc10f83f9031a0fdc44e805306fe02e402180c480c301245d1802303a631042cc801101a2249c5af892300b2024c55580510426025c4ef8c7b00da094c122863d16ea002c5748353010a12944c288d5061e32dc02e8d091a56148403080230092248c2cc801101a2084c4938059012e06fc0878af10a42074c5af8253048a18f45ba800b17462ba41a9808500a2277c63d84a5130a23540498aab061e32dc02e8d090052310469584f909de020c0118599002208340898a1d0f960732041ccf9002e163c1c089b71a362c6c346868f04822a5c5b482e7153a141c582813f09ae0bfc647808f01210186262821101061f2c0304083812a33e4041409b8a0a23bc0714083991e0bfa036c253048a2ba409f8a9d08da2da2030c58d0135005e0248923037e06640fc820513be261421f843d129231ec0aa80171746074c129824515d20c3c65b805d1a121824030817502ce23bc5968b3d191e0f645b48a9d027e0bfc1e684d3005e041a02cc04903a62d7c12982450c7a2dd40058ba315d20d4c0428923124e0c3c65b82a300a2008c2cc801101a2084c02e8d090052310469581eb0a1e31ec58d84a500da04cc3208043098a30b452b8a2500b216641068113143a1f2c0e6405999f2020c43b886f00b2165c01487110a0a23bc57f893b0f321a640744059991e0bc417f8a9d0b4202cc2998b69013a104402c40838b3208340898a1d07b501b602481d316be094c122863d16ea002c5d18ae906a6021449380510046166400880d1042631ec2528923061e32dc151805d1a1231046958521010630b452b8a25015a249c15180510046166400880d1042631ec62080491746074c5af8253048a2ba40418c2d14ae2894290863d16ea002c1a98085094a248c0f58b1b0a1e0c3c65b805d1a1208340898a1d005234ac35b864303be33e412183db0f721ed443b8c8f05fe06142ae80630baa0c04596806c815b13141088095191e0bfc67c87cb0b1a234404dc87508f902563dc87110dad024609b8521196e28d41cb8a970abe1574044818516d21e6c54e81f1111a07b2041c0230b3200441068113143a21e41ed40618046012449181bf12ce0184304406d89f218f45ba87b50a62151421c81831556144454b81d103f605ec641813f0be2261c1ba82bc80a3004401180491246068c028806b00ca01b4000856480db24943cf8879124606942ff81130b32287403280010e361f8c36185830d7a259c355887b00da24943cf87c91442143c28b809110ca207440b893280db08442cb83290a1e173c0f4881710c901ae492879f10f2044c2cc8a1d105e03b2032c9250f3e21e40d285ff0226166450e820d01a20aec1098613036217d44ef822d10f60abc03282110b2e067c379873b0e7a0922032c4f90f9223a4297835880c71a64356405d88a2101c11e8349071a046c0968a6d086d010e43c820d01620342016c1d916d2177c54e8d23111a15f452e402b88da0f6455580e50406034a014c6a30f76130a00ac15b058d004600a892700260044014892b0092248c0fe8667022210942b2802d08d1005649380130022230c014892b0046012449185fd0b3200543f3834906ca109449481b5139615942c688750d8e07ac1068144802b008c2cc8011124e1c740248923002a120423b846f084e182c015892500ba1f543f58929143a252c4ac804280bb0044011871d0092248c240860b124a1664015842708de11dc23f89271256114425481350bfa230c20d8a1d038a1e343d1804300c90056493892b08a212a409a840704f6008c2cc80110bfa08f400988c30e3a00a4024892300da01743ea87e9114a1fac1438929041a24cc50e8213088e0e2c0ca843f06ee0dfc07f80150f3e182c487830f00d607aa02ec9271256114425481350046166400885fd0e3a00a402489230836287402e815b138e05d4082860b124a2514121405d80461664493892b08a212a409a80110bfa106c50e88c300ca34ac0118599124e24ac22884a9026a00442fe841b143a25dc203827b0fea08f400980291a16012449184cf088e0ef4450805d0b1a21d40e685bf00c5017667c805d013e026c04b8a3b037e249202ecc7b076a123c647804912461144203806d03a62dd431e800b0e3a2e8c0f581f503e6)))) (q (q (ReplayFast.packedGroup 6 0x1afc1cc8a2910f61e643d088890d8a208440f881b0d761cfc3a48221013a24e432582110bca16ca017c0051a1213dc5558049124631ec493823d080e004400a8481004616640898a1d002e33e40148cb708de11dc6208d2b03a62e8c10680d10486055c1ed87b90f6a0b2443b886f191e01040178019165a1d6426f830108da16a454b85d500a62c6c59f86b5064e283c3c080fb153a0cb202cc93d036e0fb414f80ee800f346c68e81850796001c02c402b82ae16fc52d4005924e0a8c02489230022005424080230b32044c50e801719f200a465b846f08ee310469581d31746001408a871b0fc60fec1cc8a5b14522a5c3cc87a1185a2224016836f00321cb40c38309048a2ba452b8b1100a61dac2d4879b03e20a140ec85df1a46297450780610d6900160248923124e004400a8481004616640898a1d002e33e40148cb708de11dc6208d2b03a62e8c10680d10486055c1ed87b90f6a21dc4378c8f003200b401787590b521e6c0f8828503b2177c6918a5d141e1ad4596805307b211b446c8aab012601240e9892300560f64028800480c3323c3dc850511de25fc36c873f0ec9014e61682a318820c241228ae914ae0dc44468a9d16be2da2002c00513810146011813709de01d454b87a300871a342578a7c805f0a8c616836f0e5a2c4452b8ae9048a2d7c129402d9a36347426283cd030a210401b82a1005e001c34c81ff020e134a00cc63f0046168429082f5036e14cc1fb8037054200bc0c685e500c6042402940178f96163446888750e121b1c4008a290e36201c35d4015988234ac493804903a618f45ba800b0022008c5d189230b32014400b8125024609342f780ed00d60004006830f00ba32dc6848b5f04a609145748353010a006402481d3124e014449180230022005c035800d16be094c122863d16ea002c5d18ae906a6021402e8d09061e32dc2cc80ed0fc61c6c09481250ac217bc1268113143a310469585250b1a234443a83390d8e279408e8801152e2cb4647880700ea00545b489c7153a080c5828aab1622092c32d8507186e1ef40ed81a1141e0a641bd879b03e20b740ec85df1a46128c5d18c7b1636320c548819c803333e400c8093012e15944ef832f033226144c48207040a07e463d843f087a129402c802d18f601245d181d304a60914574871b027e289454e8a5716d230b403a86c308ca2a5a016c2ff00c2323a00cc04903a6248c0068b5f04a6091431e8b7500162e8c5748353010a0174684830f196e008c0018123188207ac0fa81f318f612940168ca3194a2a3c49e82f3021e0e2c529844d00320b32016c02d124607cc0fa800d1a3634741e288430796017c0df8199040a181c4d98949008500b60168253048a2ba409f8a9d16d22cb41ec402d8ed60bfc2d48c8f0f3628d40c481f1152e0b7403a802c80c31ee4518405992920f1442184d31366010e1748325020100664a483ef01e1005e49380510022044c0118599143a34ac024892300861c6c3f18017124a21e43cf81890d86160c37a86ab152e006409988d90106131467c80590b2e207c40a88630b8e16ca02ccd09121e323c02481d30c7a2dd40058ba318561234620892303d62d7c0fa81f304a62c6c1228b2d01120c9c5748b690cb6021452b8a9d0a0e30d43de834d07d6076c14c833f0622283c65b85bd089a110c30d8ac315a500660118599002e24943cf80110226010c36186f5152e1f8c0c48c8f143a01240e9863d16ea002c5d18c2b091a1c6c35f8001124e01446208d2b12461484108807509f213bc18480610e9a091467c898515d203d41ad808514ae34242b28b2d03d62d7c0fa81f316d22c6c54e8327186a0fac624875900b21ad419f8019196e16f422684430c362b7463d8cf91906325c1ba816114ba0b143d385ed03e22b0c16e850703b2196c2ef801d1345005e00880430fc6000449380510226008c2cc8a1d00523104695804903a618f45ba800b1746248c006830f00ba32dc6848b5f04a609145748353010a005c0998587098a020c67c80910126025c2b28aab13be259c0cc8985013608140fc8c7b11aa10fc64784a5015a1c6c65285a101660bd41758037043e0fe41fb89b70e8e1d0c35d8793047e0b22056c2ff027e2a742368b68812300440218017010633e409984c511b201245d181d3124e0144491800d16be094c1228ae900ba34241878cb70fc61c6c08980230b32287435f887b188234ac0f5850f18f60ca405680491246165c3f1871b0226166450e80290f721414477809b0db218cc0ae87650dc61a640e4809107b502b664780ad027e2a745b48b2d07b102b602481d304a6091431e8b7500162e8c5748353010a12940f5850f11b20bfc14c82ef0b521e6c0f882dd03b2177c6918a5d141e0a4c64b8c83015a2c6c31e8b750092074c5d18923165a00ac5b48a9d0f7a141c32d822f064e2aac54b8203048e2aca056c88d153a2da459683d881231d9c44940838b0e04cc3f188d110ea1b1c27140178092074c4938051124600345af8253048a18f45ba800b17462ba41a9808500ba34241878cb70022010c3f1871b0226008c2cc8a1d0d7e31046958521042213e40308cf900da323c0418093012e2aac4ef898518f6129400b83811a362c6c17f824113ba04fa041c01100861f8c38d81130046166450e86bf0422) (ReplayFast.packedGroup 6 0x99469581fd09f213bc35b806d00160924647862f0c5a090c119801902aa04ac58d84db08622aac2a88c7b02fa05a447c812f003a0882012c9c10422165c12183370f7200646478155025605fc58d85e9064e31ec2d98193003b1b140464019991e249c1518c2d06de31043968ba316be074c129818706f22ba452b8b1116d2248c006819b112a34ac22a838b037e01bc63d8965016e2c6c68480ab064e007200ac04903a6001400889230336225408980230b3228740048017125212044938b5f04a600ac616836f18820a8c3968cf9196e11bc23b802904ca18f46958ba3041a034412183db0f721ed443b886f191e00b400c80250046012400280110226166450e89230902090c3dc8c8f01a208340e9819b112a005c494892716be094c0158c2d06de3104151872d19f232dc1328d2b174604cc10c80510076008c2cc801101a20834099813709de011c4e48043152e008c0088049000a00a40898599143a248c240819b112a0f6c43b886f04861ed431f84f90016074c0998051061213bc09b8b2d124e08cc0158c2d06de3104151872d001a005c67c8929196e09940fe8ba316be00545b4837915d2295c588802f03ba025c0df89df02561f0c218858f060217642d24047804601242cc801101a208340898923090228744a58a970092248c00880050336225401181130b322874240802b002e24a449382190f1a1e94023802907b621dc43782430f6a18fc27c800b03a604cc0288309026e2cb41198c2d06de3104151872d001a33e465b826517462d7c00a8b6906f22ba43ef8b11005d00ee1bc885d15d2295c63d8b11144a1d6435a85a9141e0afc0f8828503b2177c6918a5d1a12101c11e866512260b22012c05f152e061c1bc8061004601240028011022616640688a1d12461204121805f152e08340cd889507b62cb43dc8c8f096e249c11981d3002e24a45af8253005630b41b78c4105461cb40068cf9196e11dc1328d2b08aa07f45d18b6906f22ba452b8b1100761c8402981dd012e06fc4ef812b021e1f0c22b8c7b163600941c0832705c219940278d0905f20072029c9231636249c1518c2d06de31043968ba316be074c129837915d2295c5888b690f72323c006819b112a34ac22a8a9700ba0c9c18e805b18f605541ad87c31022115c1c08a630cca0644029403b8046004402480050226166450e820d01a2248c0cd889507b62cb425b84810486249c006801719f224a40158cb704ca11540fe878d12961e9402e81dd012e011c0df8069025606e4218805700aa00ec180406195d2217452b8b1118f61d6451285a90d6a283c15f80fb03e233f414289f503b2325c2ef8c831a46223452e8a4f1a1213dc3328aab07720eec4508b1b02f9017e3468395095e14c40c1405d952e2e8c4938b5f03a6094c1bc8ae916d2248c006819b112a34ac22a81fd16360c9c02d812b021e05540128431060200c402e806902bd01761c28305041d016e49382a3185a0dbc620872d14ae2c443dc8c8f08aa2e8c491838b037e017c03782f918f62594029c1930195011e00681fd03ba025c0df812b021e0094218820f060208ac018805a805f1ee46478923124e00340cd88951a5611540fe8ba316360c9c0f78155071606fc0378c7b12ca02dc68480ab003b064c046401589de13e420787b908aa07f428781cf136e175c1808041086214c40d4812b0c9e0b7a005c8c911f2202c3a087370f19002602480050022044c0118599143a00a413289230336225422a81fd138e06640ae81590716121c21a8a5313ae222446a89290146249c427858d10ea13e42778643061e169c0c781f7106623e40f5880b0c9e159439f8735046e2452002c0110012099400240098022008c02489231252022c3e5858d11a221d449280870b4e213c4188833045a166401480ed041a0344249810d042613e427781f70012056c0c7847f098223e440589270eea100c12d839b013a17d403b800b09f223e40a485510f6a04ec1fb877280170db41f040098b32044c3e58270800b012400881130046248c493800502b611fc0408599124a1e7c004800b022a0e62005c049124e00140048cb700460044491847f02b602044928c4118562e8c0e98b5f04a609145748a570c7a2dd4005848d010a1e7c43c806b06a201f4014859901a20194061808f0426184c25981b1138e261467c8c8f00ba2cb4101820503f231ec46a843f087a342455584a50c3611b45128b6905322a742d48c3518922b740ed8c83141e325c52e87a7002a32942d080b30a420bac3a38587043e0fdc4db40158c3618f45ba89f519fa23d468780471a3e0b0c68d8d1d078a20f426283cd09a60dcc4228841021613bc00e821d0bda0fdc53e8ac3152e02d4283400986a2248c23f815b013e0ac41368345102229fc06b844d040a0022002c9270022044c02481d300462e8c4918d2b18820054240847708de32dc2cc8029143a005c67c802b124a30b4151800506de04940918129000617bc076872d0ac2045438d87e307f60e645148a970f321e84207888900ea2cb41848053048a2ba452b8b11000e01643b585a900c2249467c86b5141e03ec67e89f5192e0afc0f8828503b2177c6918a5d1a1213dc63d8aab1906092c07e888c800b012449180150902004408980230b32287401480051a1200bc08a871b0fc6)) (q (ReplayFast.packedGroup 6 0x5445f891700a22464016871d1256249c01b84230852008400a87d5117e00d401e4021946a27e44dc8a1f047a0b8c37d84750042152448e802d002a108c495823d08520b6c039805112321ed4135891708561094012840702420b2404c821b008215ac4df855101ba121434d827d0cde05742bd403d922e249c0168015006e10a4212801f12560d941b3868b0856108c45f871d121a0084495823d06560b6c039802504b2005414087d500a2246448b891d02f20484020821b0ad615442a7827d0f0e05740e6891a806f249c00a802d0e3a014448c892b004a245c48e8407006e014448e8025124e00543ea88bf122e24640168031003500de51a89f91372114411e80130df6012200bc9170d1a010c00b4035802a014448c891700631e8c0d5804a803f0054491861100a2246448b827f0505005648e8015004a007c493892b1236245c3438923006a0ce4494401b8562018a00ac91d003e249c0288919005a24ac01289170f46246c00a801b146a1c4402582590df21bdc0e38031122e0ce448d40319252247c278859915761a3440c85230d2e12d41b1821715aa28341d282250801006e48d891d003624ac0168917124e004c012806306920ce449440218d9a1dec380401f803e00b448b80511232247c1b584810036247200fc02d00a2246448b847f0fa2247a00dc917005a24ac00d834912520ce448d401b924e004c495840700a2246448b8c41004a0a8c5af8a9505822aac1838309123e28d40238ba300421cb41bc8ae9191e32dc278836b0c7a08f4016845118f6342c22285150fea10cc5ba88d510d2293c09f8057003624a467c848f0b521e6c02c828503b2016c52e8a0f0d6a262449e8171006e0b24145401b804a249c1518b5f152a0b0448b805115560c1c18480210e5a31ec1bc8ae9123e18f44348a4f027e015c685833907062c7467b80310b52141c186801a802700b4009892b080e08f4012891702a60e2c01e82c88037325c02f829b0036007c5078ae714ba0afc02e805b069d017e64b829b141e29743d38059050a076402d805f09722b8446b40639256101c195823d08a209ec3fa840704b2243414080c680c304a409c809480bf3494093405d9a46078202dcd23024d016669581f080af129414c40078aaa001a013c0271245005600a892280ab21dc0c740538f5621c4354403b8076245a028c92b004a13dc48e404f8df21e8c50e84e70521012649583a70a51011e007891c808717f432082d48067246c3468032807712bc40c402d805a247a01ac15b030100ce2df8a02805b24ac016802509ee2472016c91b1232245c34684f1068212bc0164025804a247a018ca95122e2464555895d05cd00be41380ea805b24b42fe816d03c500ae30b802a804f080c4b381e4804b245c48d868d124a12ec3d4802509e212c401389248057233c3a840279236045c25d887904b9009648b84e50a39008e2b5883f107615aa00ec41f0c2d0066493823d13f20a5a00bc4b50421005634185bb097d002e23f800a8023083c0138416801b246410180a1017d002e1a8814c80131fac45b4007812a15aa001c003125a001c3f385fd0841001e001892d0e3a001c001892d125223043ea877e800f000c4968265000624b40038cb7163609cc48d80491746248c4958d0b091e249c333823d080e2dd422384610bfa230c38e8829112201e42108a6b11a610ec6478cf90fd223842548519076204b44508009076a182c1cf8599124a2a5c0f1820d143a090c119878d037a310401a82a309ee0c5c04482c90f4214443968aab061201040bb824506022cb454e8ae900621344582888d18f60eb45888a2504be34ac0a6825b08e211ec517829d01fe22642b280cc8013246404983930999001e001892d000e1f8432b8420800f000c4938829125a17f4495840708c208f419588c31236001c49288790e3a1bc446984a9076204b403f807b051e085415981e310fe12cc15686a6800f01244918003125a001c3f0892b1186249c195800d04b208f420384610bfa20a40048003125a17f428c88f114d50026189800905021c74469400992560ad416788d30065001e001892d0bfa1082002c92d0e521f8409e40039236000c49286f10006249443c8011022601244918005033622540fe80c1138e120401540038022044c0248923000a066c44a8d2b03fa074c0118ba304ca16640148a1d001204940918129000609342f780ed0ac204543f18017145224a467c89271882103c444849d001a1de45968cb70732296c1fd8b5f07b21e643d08c2d152e094c0108b6906f21cb45748a571622002c2378059000e090c19b87b90032323c0aa812b0eb22c6c26d85a9064e2aac63d8193067a28944468909075a1ad42f88a0f06f9002e22a8923033607f40cc838b14a5002602480050022044c0118599143a00a413289230336225469581fd03a62e8c004848108ee11bc00b8cb7005624a467c8c2d06de249c62082a30e5a2d7c1298015022a1c6c3f186bf07320fec51487990f422a5c0168b2d030e2da41bc8ae914ae2c4401280230022012449180050336225408985990012120449382a3143a00ac616836f18821cb45d1801712522d7c0e98253002a04541fd8a970fc628a4596818706f22ba452b8b1108ee11bc01483990f421e6401688890e361afc43d8cf9196e) (q (ReplayFast.packedGroup 5 0x249c040801912361a3438881430021001e48f8009000e24b447285fd14d5001e0008025123e24740078923000e002c49340079236247c494858d0012245c34687a309e223442d285230286058c0514001923e002448b80070cfe005c00989290bee278448e80151236050405e85bb09d6070448c80451386034426e80010019005648b89e100121be437b80d11235004e48b80070cfe00243e5891b006616ec53a86f714a219d400d8009000e1f2c48d8303111629d42dd82cb122e19fc00980170f121e1400a401b8036245c003867f002600243e5801709e21e8c388832311a20e1c3868751032e1edc32c8616803700243e58007122e005c33f87a30e2223441d18260802f001c007891c802b13c429e801d005900460048917125221b4306400d923a080c0128a29124e103c2cf828905ae003426480670462259c23c8010800f248c48e8023123600d400380090226245c27887a30a46005401d824f0f1a245c3d1891b10320d8c0048265125a001c48e8923004600d4012848101520ac4493800d04b2283400d89df0376009a00ac00904ca24b400a85731439005637d8927066a00340104007923624744918023006a245c3d184f100120054003803b0a46156c2ac85570a6e14b429a802b006e00bc0898599049e007c01884dd143a1e4435f802910f6125c2cb80170c6500be101849d00e21e441278217124e00fc19a83df005d00d602a89170d1a13c400489290f96234443a858d0d6224a443a80090f96245c3d1852302861224051888b02d2219451485b7009d00a652189168047246c48b868d12321e8c40784f10a46155c2ac803b002a015400481130b3200a4127803109ba287435f82110046161c2cb85b30bce233c4db402b80aa24b43f088c30e3a1ccc514849b0d01001e48b84f10f46148c2ab855900aa002438880350052001c2f3802a806f00241324035922e13c43d1852300aa00240148061000e008c2cb85b28063002448b87a300760342016c58d015d00864938919004a245c101803f1482187414a80a7014a0134107401f8902254200dc1a3034a06fa00cc7a3122d005e2ff8a2a802b245c34684b4802723340294009802a00b448b8013123e230c00b892900a224642fe892b0692069c00488b7148a249c11e8a390836246a00bc02d00a2246448b8013123e0054495892906921c74012891d124e006c1e4891b122e13c446187a30366005a009c015003e008448e891700a22464012802d0e3a1424495835d07fa28d40d68019124e0cdc22880130231008648b801500a2008448c88bf0faa00c2010c01f123a00b4495802506ba006c493401f803e) (ReplayFast.packedGroup 1 0x91f0006249c000800512450006000891b00722472001c00312390016003800b123e0014004400b923a00040ad847f122e247c2788007004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008204000008040000400000000000000009000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008204000008040000400000000000000009000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008204000008040000400000000000000009000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 84, 87, 154, 174, 183, 206, 213, 219, 235, 250] 0x400080008204000008040000400000000000000009000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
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

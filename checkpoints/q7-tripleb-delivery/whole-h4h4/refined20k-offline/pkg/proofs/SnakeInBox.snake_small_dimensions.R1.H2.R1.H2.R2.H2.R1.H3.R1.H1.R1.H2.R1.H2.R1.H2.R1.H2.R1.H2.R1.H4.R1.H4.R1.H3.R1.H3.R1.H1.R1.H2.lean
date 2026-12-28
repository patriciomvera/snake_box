import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x11562326a)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15623c45883) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x14ce9228a)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10716d) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1422744a81d) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d857) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4b857)) (.fork (leaf 0x1aa2d44a893) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1736df2a0)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1de3a473867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13a8c4)) (leaf 0x1622bc48831)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15e6b5568)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e61d439833) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1822844f89d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ee76282)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1be36c6589b)) (.fork (leaf 0x1b22e44c889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2b3)) (leaf 0x1ba344668c5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239454869)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 49 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(start h 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29847) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c234466891)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x148860)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1be2844f88f) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x13866927e)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e859) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1816fb2a8)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e42c839) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722a452889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x12be50278)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x340580a012223846010) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x165ec4586)) (leaf 0x19a31461845)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227448821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x145e84506)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xf61bc3582b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c6384f)) (.fork (leaf 0x12622c41803) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 51 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11862926c)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2444688b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15069928c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1de1bc35867) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13f8ce)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0x10f195) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x17a6ed2a4)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1de39c53867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b8c6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21642b819) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba3646a895)) (.fork (leaf 0x16224447889) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1626bd296)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e61ec39833) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d639c718a3)) (.fork (leaf 0x14227c48821) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14267d4f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda1ac3184b) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b62744d893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1d62ec558a3) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 45 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 50 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x139842)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023c4778e9))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae35469893)) (.fork (leaf 0x19e2444788b) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x159eac292)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021c436831) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x13b66f280)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1422644b889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1568fc)) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e2b45588b) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12fe5827a)) (leaf 0x17a2d459835)) (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b235c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x16c6d129c)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ea1d439835) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x14968b288)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac2582b) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1422744d895) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c6384f)) (.fork (leaf 0x19224444809) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 48 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 43 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116e2626c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1962ac45883) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x14685c)) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21bc3384f) (leaf 0x5602c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744a81d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1346614c0)) (leaf 0x17e2dc59837)) (.fork (leaf 0xfe17c2d857) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x176ee62a2)) (leaf 0x1a232463889)) (.fork (leaf 0xee1cc33837) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x125e44274)) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b819) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e635c69893)) (.fork (leaf 0x11018f) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1616bb296)) (leaf 0x1c631461883)) (.fork (leaf 0x1e61dc39833) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1c22844f899) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14167b284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433829) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f636c698cb)) (.fork (leaf 0x17627c4e89b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2bb)) (leaf 0x1da374668c5)) (.fork (leaf 0x1021f43a86d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 50 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(start h 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11e635270)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233448851)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1576a7290)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x10c16f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1181df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x13a66d280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be3746d89b)) (.fork (leaf 0x10d197) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x184f022aa)) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d22e454889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x12de54278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a625449883) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1696cb29a)) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21d439835) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1c629451883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1448d8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61ac3184b) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3446784f)) (.fork (leaf 0x18624c41803) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1da2f45688d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 60 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 35 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11a62d26e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e234467891)) (.fork (leaf 0x19a2344580d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13766727e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17def42a6)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15229c52889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x129e4c276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1a224446889) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x164ec2298)) (leaf 0x1aa324628c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x102145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1c22844e899) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x144e82286)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d81b) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1d638c6586b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12263d272)) (leaf 0x1622bc54831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635469853)) (.fork (leaf 0x15e27c4788b) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14a864)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf61d439853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e639c728e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x141852)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x10b139) (leaf 0x1be36c698cb)) (.fork (leaf 0x1722644a889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1578fe)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d62b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x13e84c)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x16a2644a893) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x16fed829e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21dc39867) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14585a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a26c4681d) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be33c4784f)) (.fork (leaf 0x11e23445883) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13683c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15626c45883) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe21bc3584f) (leaf 0x4e01c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1422744681d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b81f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee35c4b857)) (.fork (leaf 0x16a2744c895) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x151872)) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe1dc39837) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15eeb656a)) (leaf 0x19631461883)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d6394718a3)) (.fork (leaf 0x14227c4e821) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x142854)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2b7)) (leaf 0x1da374688cd)) (.fork (leaf 0x102a03) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 49 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(start h 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1388c0)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xbe15c23817) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e234466891)) (.fork (leaf 0x19a2744680d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1566a5290)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10116f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x140850)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10218428821) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1101d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x15587a)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722c454889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x12ce52278)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb614c2581b) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13625449883) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x168eca29a)) (leaf 0x1ca31461845)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15629451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x146685508)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3446788f)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2b45288d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 42 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13783e)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1ae1642b847) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344678c9)) (.fork (leaf 0x19a2744688b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14785e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x72064))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b893) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x153876)) (leaf 0x1b234464889)) (.fork (leaf 0x1ee1dc33857) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128e4a276)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f63cc71873))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3646a895)) (.fork (leaf 0x14224446889) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c868)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e61cc31833) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844f821) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x142e7e4fa)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d88b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021fc3783f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1d62ec5582b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x12163b272)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x15aeae292)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1d439863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x13be70280)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x104139) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x188f0a2ac)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1f61ec3986b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2b45582b) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x130e5a27a)) (leaf 0x16a2cc52835)) (.fork (leaf 0xba16c2a81d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14f86e)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x149e8c288)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x17a2744d895) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19e31c4784f)) (.fork (leaf 0x19226444809) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 48 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 61 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 43 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11762744c)) (leaf 0x1de2fc588af)) (.fork (leaf 0xee17c2c857) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2444688b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x14f69728c)) (leaf 0x1822f45689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x5d03a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x134e624c2)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x152874)) (leaf 0x1d232463889)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x126e46274)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e636c69893)) (.fork (leaf 0x12223c46889) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x161ebc296)) (leaf 0x1a631c61883)) (.fork (leaf 0xf61cc29833) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1822844f891) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141e7c4f6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b634c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bf)) (leaf 0x1da3746688d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 45 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae354698c3)) (.fork (leaf 0x13e2444788b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x149862)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021c437831) (leaf 0x12222408809))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13ae6e280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31823) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x117197) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x185703604)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13d8ca)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b616c2581b) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c69857)) (.fork (leaf 0x1a625c49883) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14e86c)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1d439835) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x148e8a288)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x13224444809) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 60 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11b62f26e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xbe15c29817) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x153ea028e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c6785f)) (.fork (leaf 0x14227c4d897) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x154878)) (leaf 0x19e334658c3)) (.fork (leaf 0x10c177) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d22a453889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x13c848)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1a228448889) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1656c3584)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x145683504)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x17627c4d893) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1be344678c7)) (.fork (leaf 0x20220438861) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 51 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 42 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12363f272)) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635469893)) (.fork (leaf 0x13e23c4580f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15deb4294)) (leaf 0x118a2f)) (.fork (leaf 0x1e61d439863) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4e899) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13de74282)) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc33847) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1722844c889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18c7112ae)) (leaf 0x1d636c6584b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x132e5e27c)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be35c63857)) (.fork (leaf 0x16a2744a893) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x150870)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21dc39837) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca29451825) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x14c69128a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x5))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2844e895) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x15623445883) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 49 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x115623444)) (leaf 0x1622bc5582f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19623c45883) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe21bc35867) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17a2844e88d) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1aa25449815) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x173ee02a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x124e42274)) (leaf 0x1e22c457831)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15eeb6294)) (leaf 0x18e31461883)) (.fork (leaf 0xf61dc39853) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1c22844f89d) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13f677282)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1be36c6585b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2b5)) (leaf 0x1a23346288d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762bc558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 40 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(start h 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c234466851)) (.fork (leaf 0x15a2744680d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1488e0)) (leaf 0x1822fc5789f)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1be2844f81f) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1386694d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x181efc2a8)) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1d22a452889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x12c651278)) (leaf 0x1762dc59833)) (.fork (leaf 0xf616c2984b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12e25449883) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14d86a)) (leaf 0x1ca354628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14e29451883) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x146685286)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b627c4d88b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c688cf)) (.fork (leaf 0x14622c41803) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1622b44682d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(prev h 38 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118e2a26c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xb215c23817) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x15a2744688b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x150e9a28c)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x6a054))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x13666527e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17aeee2a4)) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x128649276)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b235462895)) (.fork (leaf 0x1a224447889) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1626bd578)) (leaf 0x1c634c61883)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1d639c71863)) (.fork (leaf 0x1822844f821) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x142e7e284)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc5d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021fc3b83f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 29 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 45 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 50 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1398c2)) (leaf 0x1622bc56831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b6354698c3)) (.fork (leaf 0x15e27c4888f) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15a6ad292)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10ca17) (leaf 0x202384688a1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x13b66f4dc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63746d89b)) (.fork (leaf 0x1722644b889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1887092ac)) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13065927a)) (leaf 0x16a2cc52895)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x16ced229c)) (leaf 0x19e324638c3)) (.fork (leaf 0xf21d42a835) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14968b514)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f460881))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17a2844e89b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de33c6384f)) (.fork (leaf 0x15226444809) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 48 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 61 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 53 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762726c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c2344678cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1468dc)) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744681d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x134e6227c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e1f5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1776e72a2)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc2b837) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x126645274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e636c698c3)) (.fork (leaf 0x11318f) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1616bb574)) (leaf 0x19631c61883)) (.fork (leaf 0x1e61ec39863) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4c821) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x141e7c284)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b634c6589b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bd)) (leaf 0x1da3346288d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762bc5582b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 50 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11ee36270)) (leaf 0x1622bc568a9)) (.fork (leaf 0xee15c23817) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10f18d) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x157ea8290)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021c43786d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x2023846f8dd)) (.fork (leaf 0x1be27c4b81f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13a66d4d8)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31843) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x114197) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1857032aa)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1d239c728c9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x13d84a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16625c49883) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1696cb594)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1d439855) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea394628a5)) (.fork (leaf 0x15629c51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x148689288)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd618c2582b) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c4784f)) (.fork (leaf 0x18628c41803) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 39 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 60 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(prev h 52 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 43 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11ae2e26e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c2344668c9)) (.fork (leaf 0x15a2744888d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x15369f28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde19c2782f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1376674cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e6f52a6)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x106a0b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1622a453889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12a64d276)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe16c2981b) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1aa3144a855)) (.fork (leaf 0x16228448889) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1656c3298)) (leaf 0x1ca324628c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422744c821) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x145683286)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2022043e861) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 58 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x122e3e272)) (leaf 0x1822c457891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x15d6b3294)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ce394718c3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1418d2)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce19c31847) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1b22644a889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x18bf102ae)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762b45588b) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13e8cc)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c63897)) (.fork (leaf 0x1aa2644a893) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1706d929e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21dc39857) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14be9028a)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x2023c460881))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17a2744d81d) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x13623445883) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622bc558a7) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 49 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1368bc)) (leaf 0x1622bc5388f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19626c45883) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14d693524)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2544681d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13466127c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744c895) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1518f2)) (leaf 0x19231c62889)) (.fork (leaf 0xee1cc33857) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ca2b452825) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x125643484)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642b849) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14b866)) (leaf 0x1a631461883)) (.fork (leaf 0x1e61dc39863) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d639471863)) (.fork (leaf 0x1822844f899) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1428d4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2b9)) (leaf 0x1ba3446688d)) (.fork (leaf 0x104a07) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 33 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(start h 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x11de34270)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xee17c2b817) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x156ea6290)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x108a0f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1408d0)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1558fa)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1d22c454889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x12d653278)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16625449883) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x168eca592)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21d439855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d2394628a5)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x144858)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x17627c4d81b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3446784f)) (.fork (leaf 0x14624c41803) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45282d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 31 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 52 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1378be)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee1642b817) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c234467891)) (.fork (leaf 0x19a2b44688b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1478de)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde1ac2782f) (leaf 0x79072))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x136e664ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1538f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba35462855)) (.fork (leaf 0x16224446889) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x14c8e8)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1438d6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xf61b43582b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12681c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 38 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x121e3c272)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635469893)) (.fork (leaf 0x19e2bc4888f) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15b6af292)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d639c728e3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13be704de)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15787e)) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239c54869)) (.fork (leaf 0x1762b4558a3) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x13165b27a)) (leaf 0x1ea2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2644a893) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14f8ee)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x149e8c516)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ba2744d895) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1922a444809) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 48 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x117e2826c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xbe1642b817) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2444688b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x14fe9828c)) (leaf 0x17a2d45689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x6604c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13f84e)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1528f4)) (leaf 0x1a232462889)) (.fork (leaf 0xfe1dc33857) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13b846)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc698b3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea35469895)) (.fork (leaf 0x14224447889) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x161ebc576)) (leaf 0x1a632c61883)) (.fork (leaf 0x1e61ec39853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d639c718c3)) (.fork (leaf 0x1c22844f891) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14267d284)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf61b435863) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c6989b)) (.fork (leaf 0x1762744d893) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 45 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11fe38270)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x114a27))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x15e2444788b) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1498e2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021c436851) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10813f) (leaf 0x2023846f8d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13ae6e4da)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba36c6589b)) (.fork (leaf 0x13225c4a889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x15687c)) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d239c72869)) (.fork (leaf 0x1762bc568ab) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12f65727a)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16626c49883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x14e8ec)) (leaf 0x1ca33462845)) (.fork (leaf 0xea1cc2a835) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62cc51883) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x148e8a512)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be33c6388f)) (.fork (leaf 0x15224444809) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 43 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xae14c23817) (leaf 0x1de3ac5786f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1a233464851)) (.fork (leaf 0x19a2b44888d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1546a128e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1bc2782f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14227c4b88f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x137e684ce)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1548f8)) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021e43b839) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1622a452889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13c8c8)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x165ec4298)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1c22844e891) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x145e84286)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x110a1f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b627c4d893) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c6388f)) (.fork (leaf 0x20220438841) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 51 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13a844)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215c2a849) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15e6b5294)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4e891) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13e675282)) (leaf 0x1722d44c839)) (.fork (leaf 0xee1bc33827) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22844c889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x18ff1862e)) (leaf 0x1a23346588d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1d239464869)) (.fork (leaf 0x1762b45582b) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1aa2744a893) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1508f0)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21dc33857) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x14c691520)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10216d) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1ba2844e895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13623c45883) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbe68682e5046a0b52196c79110390cae11382d88653110c21f81b085e71eb4179432793fe37cc501432598d2382463243239a0a0264172811886432d545ab81ae861f283c50481b2861b1c54682430596162c546914303859a299454781b285ef1c6468242f38f222d5c3b842f1904e375441042ef829e05440d842e987aa0f4c0d642e794023442166cd1314c2065c53242cb87920f1c0d642c9a37e473a10bc21720790b1e10b903a858b085c81c42c3842e40da160c217206907ae0f58f50857f07ac7a742bd83d63d3215dc1eb1e950ad60f58f4883f307e47a142a783f23d02149c1f91e7d0a2e0fc8f3c851307e479d41fd83fa3c92143c1fd1e4509f60fe8f2084f707f478f427983fa3c72138c00b1e2909be1038ebc84c3081c75d425d840e3ae212cc2071d6d095e05e8e9a84030804745425584023a22101c2031cf9082e1018e7a83ef39b410581f71cbd094e1058e5a830733f40c1425195ba37f4570424d9a0e02cc24a81408497209c6d9882484930f3c0d642479a2214341b8839a848b1d343a78d22848734544b48bab16e508be0a28d068443413c828821d930a0dcc6884217a0620004819421396b22d6c0d742099a121fd46d487f2840b0eec21f8361086d07fe7498e95013b1a3404e8d12816f1a9405b8d0a83fb3c640e58f1a83f33cdc3cb8f3883e73c9c6b18f2883e33d4c7aa81c7838e1ed468441eb9e8a07447a340ef81de3432098cf051e063b5c6ae8ed882473bb40918eee8017002c77f8eed1dde079c00581fb040e3bfc0988ead1d7a3b3c0058207017a3bfc0988f011dca3b9c76b8ed91d963aec1098eaa83cf3b046ac8ec282633bbc7768ea31a963a92005c2170262081c75f81fb1d62081475082011d2207c40f581f303f207f40f3800b239a472c710400b801638ba0f3c1e71c7907f60fe8e4683f307e472a41f383e639920f5c1eb1ce907c60ff8e828263081c0fd80bd0402080c7698ed51d823b0c75e8ead1d5e3a8c7528e9d1d1639f409881f703e2397472f8e591c9a02fc72541319cda399c73481310411085e10381fb017a3ba47758ed71db2083c7678ebd1d5e084e74d8e931a863a52107ced91dae3b046a98ec28417082c72481b51c95082e0f88e4c84131c9468342079d66073475a41fb817a081474f40bd840e08240fd81f703e239bc7388e691cba397c72c8e4d017a392a104c2031cfd081e1008e8c840b081410181ff1d0108161008e8e840739dc0018e7884033a140db8e8683ff07ac0fd8e7283d707cc0f58e6283e707e40f98e5283f307f40fc8e4483fb07f40ff91cb2392387a0ffc00b1c5907f60f38e3a83f707ac0fb8e6083d707cc0f58e5083e707e40f98e4283f307e40fd91c9238e38720fdc00b1c5507e60f38e3883ef07ac0f88e4e83d707cc0f58e4083e707cc0fb91c7238a386a0fbc00b1c5107ce0f38e3683e307ac71f81f103e6470c8e08e1683e7002c71241f183ce38ca0f5c1eb03e247148e18e1883e3002c71341eb9c6a079e6808e30801733f471140098012369c00541e18012369400541dd8012368c00541db8012368400541d38012366c00540078012361c0054005800a34cc00341d1800a34c400341cd800a34bc0034003800a34b40034001800234ac00141cb800234a400141b78002349c00141b58002349400141b39a0633fc68f41b19a0233f468e41af99fe340c68d41ad99fa340468c41ab801633cc00441a99962002a0d3ccaf00150696656800a83472cac00541a19332001a0cfc997000d06764ca80068333264c00341979322001a0cac98f000d06464c68006831f262c003418d9312001a0c5c987000d061e4a98002830b253c001417d9296000a0bcc949000505de4a3800282e7250c00141718f52001a0b7c7a7000d05b63d1800682d71e8400341698f3e001a0b3c79d000d05963cd800682c31e64003415d8eda000a0a6c7690005050e3b38002827b1b04003412d8d7e001a088c6bd000d043e35d8006821b1ae4003410b8d6e001a084c6b5000d041e359800682071ac400341018d5e001a07fc66f000503f6334800281f7199c00140f98cca000a07bc6630005032e32f80068193197400340c78cb2001a062c655000d030e32880068183181400140bf8bf6000a05ec5f9000502ee00385f7000902e600385f5000902b600385f30009029e00385f10009029600385ef0009028e00385ed0009028600185eb0001027e00185e90001022e00185e70001021e00185e50001021600185e30001020e00185e10001020600485dd001501fe00485db001501f62eb800880f7174c00440798b9e002203bc59f001101d61bf800480e70dec002407186f20012037c377000901b61ba800480d70d2c000406986860002033c3410001019619b800880c706bc00240618356001202ec0cb0009015e063800480ab0314002405181820012025c0bd0009012605d8004808f02e4002404580fa001201ac07b000900ce03b8004806301cc002402f80e20012016c06f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3f40c34377935227420bec415085600ec01c8033007a00a40158025004e000c0da817c830f061c1bb417d9a0a05f425c80b70272342424883790f0234520becd05016e04e420d849f1a2205f421283a1089e146436584b708aa12940d9810b093912e649d82d2893b127439a44b79a121e5468584b712762014408837d0fe112de1fa8491094512966878199033e273a251cd09100e204c3f8437b8cfa0dea0becd05016e106c6848d0f094206cc33b82d3127612441bc84a3035e05cc0be89d089471de468a42d39a1a0b4c6bd83568943343c0c5818d139d127e2298d0d125e24ec685822706ad106e37b86ff083612766d7873689231bd437e873488ef343c18789a113a511964b78d1488c734243f881690fdd11262248d0888ab2e6c7098b9e832f043c0cb441b8dee1bfc39a4197832e06ca209c4131a111056215803b1a12343c01c8d0508aa118c01c803d1a1e00ec684842b08aa00a401381b508361052231cccd069a0ff422dc4871a21115e2088d0c88ab10ac09c80b70076342468780391a0a00f4014802715f234341bf891705a624ec2298d11090e33241fe4453964a19041fa444f9a2214341d0440d881a342a225c6c50ce911260b7816d0fd9111e3c081b2885b344428b83a08857352468341979a1e065c0ce89ce832f043c0cb44299a1220ac3b987f6884f2fa470a8be6884728146d98a02884308b42b2441f9a1e27446fb89ce87f746740ee919e8697207c3eb881c85b300e4682809d0696341c05b83fb05b200ec6848d0f006600f4014802b004a009c0da800d15f20dfc686891705a2089c685893706b6108c685841f1a220cf41a1839f0a32087464d83210841108e5fd8cc91352084c3d98be488431e545cc441f9a0e2c6c32083f485b3009c0148039007a343c01d8d091a1a341457c837f122e0df416c8d0b046e1076497840c87130e2468243f587ea341a20dc1b5004a00e401e803b1a1e34346848d050066000c015800f0b7a17042088d1115f21b2c590837f15be2b8438b89a5149a1cf40d784250742143428b851906421e4449d87ad104a20ac3ee81b305e6313c20ccb9903222e82209c16102ca1fb21fdc0391a0a343c1a58d0707f633341fe803b1a1200e46878d050696341c1fd8d0d0826121c68843fd95f21b2c59083fc882f341c407880d07e9105668680b71a0a16f42e08af90d962c841bf8adf15c2245c1be89a5149a0b6468581af046e24bc3c78c9b1129104e208834d97f61ecc1a644118b7a170457c899f07a1103e1908c6087f70d2c68380391a0a343c1fd8d1115f21b2c590848707fd103664d879511290ffe66483fd93522b7a1fdc34b1a0e02dc01c8d05013a00ec6848d0f007a00a40138b2515f21b2c1bf8d0d122e0b4416982271a1624dc320872e87f3343c5068c0113a50fd63978dc10e61069668583d7112a06941f8cc971a450fae4338865035d0dfe1bf8d0486970fac688803b1a12343c1a58bfb006600ac0128d49073e30644d487b317ce33221f5c34b1a1e268401d8d0917f61ecc60e8be717d238521a5c0391a0a027401d8d091a1e00c401e8029004a009c1a58d490f2a342c6a3822f15f21b2c1be87108353342468789d30352278c4f287d90fba20821f3c5bd1a190f7e686824106ad0f6e66483d98f662fba1c4caf907110d2e05a80391a0a027401880330056009401381b51a1a02cc6858d49069616f42e08349072e0c7c497822e869706d4012802b006602d40598d491a16009c0148039007a00c401d8d091a0a02746878af9071224cc1cb8d0b004e00940148039007a00c401d8d091a0a02746878af9071224cc6868bfb0696243448b891505a208dc44f8895192e06941c989a113a50d2e687803b1a1206d46858039007a341404e8bfb001a0de41ad8d0f17f62be41ae8d148693343c01c8d0515f2342c01d8d09006200f40128027133e0f440a2893306320f641a589d306921f643ee824a87b30f5c687899f0072341457c803b1a1200f4387811117f605ae68789d302d60de21ebcd0b113e37a444b43d18d960f2658d8ade878f343448b83a3846a0b421ccc81d1bb2207a1a3c34710390e5e6858d11048e0cf41cf821d1852326c5cc8895072b219c19043939416283469143919a16326c612889510ce219419081af12fe2e621c4cd0d1a0a0b4c1178383922e0dfe3888dc10e1d0df6686891706550dee6848d0f06f21ddc3bf81af036626944ab89d086f334243f78dd90fd90dde0a681ae832f065c0d943759a2227f46fb89fa82d705ac187436f92da31dc5b7436b85a634321afcdcf06b90c0e1818d1286bb343c3bc81af133a257c4e84357859e34320d4c7891a12343c4e889d3141628341878357121a24540bc86f31a46324445b8c6b03521b0a1adca4d10ce1b4433a435994822c4c57243579a121fbc3fd87ec869b30744d0834c86971f6c3ef824a86930d2c1a44355980e34521a6ccd717cd0d2e4f1834a8693342c0da800f15be2b943688a4b035e21943d683488697342c0da800f068e20744f28adf15ca1b4452581af10ca0d2644a8c4b0ee10d1e3d68dd9103e279456f8ae50da20d1652581ae8687344419e8d8b073d0d065a68bea867f3444614839e867b0e8c688433b8f0e345219ccd0d06320b6219bc2d91a190cd60e588590eee1dc2198c793035d)) (q (ReplayFast.packedGroup 6 0x2d40158003027e05240bb8d1100660d0c1cf81b51a120b646878af906f20cf410e8c2902fa06cc25281430a0a2d345d1837f0f661fc44168453197226a41ec435d963e0d72248cf8d1f45118e7ec82a51fb5116e2528d090f662d343f88beb174620b44188cb908a7323464a8d0f1a0a114c691871314361b144e989a7035d0dfe4188a1d187505f61bf817d1a0905de01c803d004e009401880b5027e05246828d0f15f200a401d8d0905b22fec0bb87b308c5115e3d6832c88a71d043a18186889f0dc41d3442d92ba299a1bacd051a1e2be40bb41498292341a0a6ca691a25050e3c8814d182e128207dc0fb028606ba168c983184a0dd20c2c173035d05de6878d05133e1b2c4e987130e7a0c3a0b9cd0f02ee06144e8413f816a00ec6848d0f00723414018803d004a009c0da813f1a160b44216849717f60e0c2278d0f17f624bc24b86410272121c245845315f21a7420f81af02e630741ba444f9a22121c57c86cb07fd10b668587891a1220ac683837d029612544998d110f66092a206cd0b125e1a74433840c878f1b445268ae28707342441587ad0ee61fca168c13f0076342468780391a0a00f41688497070634442438af90d960ffa1c1cd0b125e125c68781390916114c57c869717f611da168c03b1a12343c5fd813f007600a40188027004a00e4682803d016a342c683814b126601f46878d09036a125424d8d1115f2267c20f83f913a6282c1878d0d0706041c34a810302021c3c4868917122a0f1c16883f1046e22743c781af02f2292c6648c60870734340da8027005200e401e8d0f007634246888d0515f2267c4e98a0b07f2342c006835b085a243448b891507e20b4411b889b116e348c6158382885b344420f8d0f1a16106c1eb84a30f1e06bc0b98c1d06e90fc664883f086b719dc1ad441b9a0a0444086870e882f0b44686437d86fa34321c1cd0f133e105c1c14391973a37cc5d043838726274a1bdc6cb06f50df6683831902950dee24b848715f20ffa09fc0b51a1e00e46828031004a009c09f8d111a1a065c24b848715f21b2c1ff435d9272105a0edd17d03b645fa09fc027005200e4682803b1a120b6405a8031007a00941ae8d091a1e34141bd8bfb1a120de409f87811a2904fe6878af9027e11da1bdc1971a190d7601d8d090072341401480271a1a0d7448b81dd06f90d760138025006202d468681971a1e00e4682803d15f20dfa16cc91706fa0774686413995f204e209fc101093e04fc16942838202042c39d41dd9afe0b420cbcd070626052a0b5c99f15c502de873844521d102d601d8d091a1e2fec0158079006600940b5833d06860874688839f185210ac0188027036a07740158079006600940b5833d06860874688839f185202d401380391a0a343c57c82d900763424018803d000600a40da83831a1a0b4c141827305a2245c1bc80b70d961c4c19d82670216065a0eecd0b07b60e520cbcd091a1e0d74689867f146a31fc19081dd032e06cc4b38a6886bb343c2bb8d1516721e040d984a512d22dda0b5c0b5007600a40138039007a342468781b502d6009c014803906f505ae5fd8d0f1a0a2be44cf89d3141634241fc8d0b05a624cc686842b02d6243448b891505a208dc0d28789061e04341c8889a82d710ac6858d0505a624cc6878d0915f20de44cf89d302d60f5c3c4830f0cee0d7468a43db925e24cc11743919922325c1c9416b821a05aa1c4c3911a150e0e6838d4702890dee686842b1a0a0b4c6a38d070c822c6c18b83f4816f343c57c868506f502d62158027005600e46828d0f00f22be401d8d09006200cc01e8029004a06d41c483831a1624cc2168d0f007634245fd8027004a00a401c803d0062343c01d8d0900f20e246828af90706342c49980b7007600a40188027004a00e4682803d036a01e46878af9083e34241c483831a1624cc686800d016a106c4868917122a0b4411b899f06b6274c1fc8a0b034a1e3c0d78179183a0f6a20dc039007a343c01d8d0515f206d420d40b79a0e02dc3208b1b07e910b6688833d06860e7c614821d072b342c3ca8c9b081a0e545cc43918f2a0e42215c0b5016e341a213d0c321a510963d98c1d1342109a20dcd0906f2341438886d106ba34521c1cd0d1a0a351c1418d0707060b4220cd12103a6448a20ad19909750ff6683831902890f4644f8d0a83bb11242098b9e82fb042c25b41398d96267c5718e0907a103f66888517073d01e601d80391a0a00cc01e8029005600940138003036a10ac20a849702fa342468783fd00f202dc09c84970836342468784571a2234342de85c10b521b2c5708a4b084a120c07e81af085a0e8422787ad0a3214141908791083224bc4918939127636bc68587371046089c0858743106220ac19b81b305ba12846908c0b03b910663c88d090f5a106c68784910e6a2094214810b0e821d0c41881b30942302c20c43fd999a0d3422d83fc8833061c20c44a1894212945cf43fb87f6468a25dc3fb234107760ee8d2289732ea45d38d22892f2c9424b8d1082fb00ec6848d0f17f605f225bc6cb0e250cd63d687910669105e6618cee830f32546468d2282fb10ac014802702fa24ec169417d807634240be87b30072341421580b70272105420d8d0f007a06d422984911a220de43f88417090e1b2c4d48ae317d2) (q (ReplayFast.packedGroup 6 0x2e0f9845303d607e41008f3503fa098412b800b017a07ec1038f151e063c5c760820f02423b0c7608f051e063a4c74a80f50de23412090ce9b1d5e048c7618ec11e0a3c0c7518ea502421c7468341239d7a3aac75d8ed11dca048c77d425784ae3b2c13881311dc10986138813104c23b9477e800b1e2d114e0f88f5e83e73dcc7b884531ec207cc7b1445384023cc415382bf050f07c47ae4201850e114c12e8efd0402098477344539e26097477b8eed1dde3c447828d5f1e0509761008ee31dc2083c101c1f71d8d08060fb82571d9907de12e845308aa0804101844f03ed11560ff8e9888a70fe4754444f889e341c73486431ccd113e733805f1cd1001e81180072049112682e800520bd10a683589bd20d910962128d07222e126c88a4425a22a125c88b44239a1e34548b78c0922d9108668a918f18f6463220dd1af03c246c2137d1b7001246e2130c2571da209bc1fc81fb1d59095e130841b03fe095a20dc3f91d5507fe74981ff1a0a026c74a41f183e23432148c2911a15104e01581af135e2b6a1fec3eb005631821fccea308563a921f8cf031e0a1d843ad81b287cf024404443db98d231ac52583ea8797343c3108af9083d0d3e1b48385069d0f1e30d87f6873f1e2c41143978d8a1b1c0d743959422343a088cd0b1a0e1a5c398811111350e2619681ae819720840b280cb03650e0e6838109025a1cc21bfc2251a41059640e816510410186685806106fb02ac0d842498796092214dc29b1a150dee5f28ddf17d90dd663d8d1486e72d0c5a281ae838f1fc46844169838e34320b0c16102d2207a1a6cd070e66040c1a5c73f03650d2663b8b3918d50d1e63b8d14868b1c5c68243439a8a09aa1a0c29f02fe09b2167cd0d047a07542de8313059d0cfe2b982a304d10bce0cd829085b308ac044429781b203740d64283896a12cc0d6425189f213ec69041a99a220e841d28d3b092e341a0d2ca1f145206ca0cbcd1312da2bbc51a8c770309040e683873302061cba0c2ca611a2505f65b78d1480c30a4414b806102f30a840d84173813204520a5d155175e455a0a4c2671a7e09aa03ccb0d1632348a02fc05f0c8a344201dc367089a10c201cc58b084100ae5268344804f26940d7400f801e00ec6848d0f006600ac0128079029200e468280271a1a009403c800f1a1e00cc01584111a22138c1cf4149869a34441cf8bfb0f66333460f8340807b292c01e4145a32a165c8cb403d934a2b72014c6cb15cd009e01d8d091a1e2fec0138025006201e401c8d050076342400781491a0e05146a38d0b07b634341fe842b1a1e00f400c81b5001a05f41f385b30b822be40cb899f13a600a40a58b1913c627941a587890f1e0c3c1ad81af1496094437a81a8829700a401c8d05001e341c0138025006201e40a481451a8e342c0be83e71a1e065c4cf8af91a1a1704215803d036a2b941e38adf02e61bd40d7878f069104fe3688a4d15b900a60da8025005600cc00780791a0e009c0188149028a351c2158d0b07b600e401d8d0d02fa065c09f85c1007a0ff40148d0f1a0a342468583e715f234342e081b5001a34444cf841f13a6278c4f2834708261e3c187835b035e05e41ec4029807200ec0078027004a00c403c81491a0e05146a38d0b07b610ac019803d000600ac0da83e7005204fc0a540299a1e341457c8d11133e2b941e380290309065e0138025006201e40a48d07028a351c68583db085600cc01581b5029505f60138025006201e40a48d07028a351c68583db085600ec6848d0f006600ac0da84251a220cf41a1839f06e6307c1ca414b8f2a0e5a09fc389016b14342274079807634246878bfb00f100a6685878f1a121eb46888d0f085200a418781b313ae062c211407980f2343c01c8d05016a01e400780391a0a343c24b845f027102d61bd8d1080f3341c03c84951a2101e60da803d007600e4682800f1a12343c21280790706343468785bd0b822be458e899f15ca0f1c0c240799a1e00ec68481b5004e009401e803100723414007807906fa1094683814b016a009c012803100f2065c68640b59a1624cc1f38af9163a33444cf83f913a62b941e38a0b061e05cc0d783eb0f5a1e3c125882d005224540d283f11b722272014cd0508360f5c08081030e1d003e012813f005600cc0078343183a00940158033027e003c1a180270076342401880b5029219040148d0b125e05f441587890f6620a20bec027004a00c405a813f029200ac019800f06861904687803b1a122fec0148d0b125e00e46828af9007a0dd40be86f51636267c141817682fb00e4682803b1a12009c012802b007a00cc09f8031016a052400783431a1e2fec57c84770e7a1b2c38b4177861e274a007c13f006600ac012800f184a0cfa007c1b50052009c0128031016a04fc0a4840d0642342c3ca8c9b125e00ec6848033000600ac0078b99174208740c8833d071225fc34b81af07d606cc3b982f282870e7c6884029804e009409f802b00723414687803b005200f4684803305b205dc688833d06860e7c614821d02861e2c22a8bfb0891050e687803b1a122fec015813f006600940bb833d06860874688839f185200e401e8027006202d40a48d051a1e2be4014803b1a120b6400181b506f205f40d9814308b600ec0148031004e009401c8d05007a) (ReplayFast.packedGroup 6 0x7c613c81f11ed102260db80d9011e08fc044435b9072086c22d4333836e1a541ad42b986660ae20c4c527031107de0fb855a841707dc779820b08463c2a13cc1f704f2106c77a41db83b610822d5d15322bd16968a8915e8b4744dc8a245a1a26e450a2cfd105058d166e87190f68b2b439487a458da1c643d22c0d0c321a915e685190b48aef428c85b4571857a422a10bd001042d15b680182168ad33f5c7f545639faa3faa2b0cfd71fd9157e7d58fbe8017002c7cd455d80163e622adcef304f107de2ad81f71d91156e7628ede84df469c13742bfa34a09ba153d1a723550a1e8d291aa81af035c7c1425381ae3e02005c0d700163e12100c2531ed5035e2ad8287057e0a9c06b82011e65156e1298f6e897f094c7b6426fa35209ba1fdd19b07f510868c58420884b462425f41dba2d6076a1fcd16707f10b1e88982c6858b44441624419a21e1064212911a883310648934455a1261126110907c857b413415e42bba0960aea149d049052510a6822828a8443001c214844920860884829444988924182214c42920dd085e809821684f7404413d4259a01e0962160d00b04a9001e2ac82c1000e402422a9018800f001c81345599fe6155e7ee85519f8e153e7d8854d9f42113e7c582b59eee0a260f88f6484f33c2410541f1884607c415a82891e563c1c13c41f183e23d5a211cef108373b1476d41ff9cb207fa164ce5703fd09be164826f083646d2137c26f23790b261648423083646ca211c26f2375076e0ed917b084645ca0edc1db23050fe61fc9179084645c21fcc1db23010b1e1638425223d0b1e20c912a858b0b14212911c858b106489442c38586109488c42c38832449215ec2bd0586088482d42c3889241a215ec42920ed0aee15d82bd0442416215ec44920cd0aee214907485270a4c15d822120ad0aee2249064852710a4839428b85160a4c110905485271124831428b885241c210bc21705161154810428b800e40ba13dc2c704f6115480f427b800e40b212cc2c504b2115480e4259800e40aa12ac2c304aa115480d4255800e40a2129c253057a035c797829284a707c47ad420b84160aec145827b1e59082e0f88f5883ff09641fc81ff04aa082c129844e89372d2c3bd885909dd125e24b849b1a0d152e00089af12fe25522a4cd0d038a095a2a3c1b70cf619d21cfc82b073d0f1e0db808d01110d3e000834e8687342441783c686830a7c0bf834306810d760db80b101110b660db82d8801300241ae42d185a23442225c1b70895151668682e50655150e63c8b4918c5150641c821b1e0a3c0c3a5874508b6057c682453f886a363421b43e781ca06dc05783bf04660f9a29dc4391a9210ca29ccadd1b922b9216acd0d082e35c416a433596ae0cd2066c1cd019914d644e8d0a8a67226468545319136342a297c8971a1514b63fb8d088807100c689452b80022552294cb711a2914964fd8d1083c307842e5411982323412291c7111a09147e3878d048a3b1c4c682451b94ce344a28cca651a25145600186608a23074c59a450993b2343a283c9d71a1d0c9e1938d108a03281468844ff93fa344227ec9ff1a2105d60e58174880310046894405880a344a203c4071a25102e2058d12894f074c25344098812344a278c1d10f5506d60db80888227044c682411d823a341208ac1151a09045e08b8d048237046c6824037836a00da1c0c005070107d60fa8d0883df07bc68444ef83961dc214ac2951a150a6614c8d0a873b0e7468844ed96e63452274cb751a2913963f98d0889c31fd468444df8fde342226ecb771a29136e4e88d0e89af275468743a5874a34421cdc39b1a2113565b68d148283050468344d385aa343216bc2d71a19134639a8d06899f06dc33a44cb8e72341a264c72f1a0d12f639b8d0684fb1cc4683425d8e66341a101cd090f662fec3f940438086343c3138d0881af09f406b8f0d1e1e3c14781813104ba035c78681311e063c1478787451a0e3bbc7798edd04063b040778ec284bb34140ab8d071dda3bcc76e820303cf3b043748ec281af12f412e8eef1dda079c12e8eed099212f406b82031dbe3b1412c83f903fe0954105844f04a6395c69b8e588993097477684bd1a0a3b6476e80d70405079e76b8edd03ce080a06bcec101ae3b0a263c22706260b6a0f6c1ed1a1103ae1c2838b0359039e07580e70359131656d8df915c1130e7c388331f110dbe1b78d14898300242d785d8828f051c683444f889e39aa12ec25d1ded10862109192897f10848c844bd84ba3be20ffc1ff1d2d0fe61fc8ea68977344c4b68b0714c112de4e98d0e878b03c411983c4894b25b453444a3a2ea30648bb43c5836e0f141f344a19fb222ac7ed449fa1ce2a44874447795f200f456e89ab035d117e4de838715b9116e4208223036600140d84455a02e098480a44539fce3fa47ec8fdb1f9a36147e2441da14a284485343a1912a342a19dc519184e344218fcd0d038a0b8c16b41bd8a2e06f427b43178c2e2742138c7b90f8206ba130cd0d062e0c7c68589371a0d095e68682eb082d083e3ca881c840f071420b40c59a1e031406489ce83fb0e8468841fb836a182a0fcc7cd0f8a06ba0c0c181067634220f9c41d1a1507ae51b8a33035d048e5fb8b4706f50486220843d1a4103d685283b7214d02f656f8e0315b5)))) (q (q (ReplayFast.packedGroup 6 0xaee31482ba83ff18a42b841f183fe0b240f840d78592035a003c2c90c5207fc003422183fe0b24314822121790a2e0ff82c90515106e0ff82c908363fd215ac2c903fe0ad2144c2c903fe0a2213cc2c903fe09e2098c2c903fe04c2251c00b0abd076e25181da87f3128c1fc45a38cae168a2d0c6570b410b1631382c4858f189c88382c68ddf195c899419b8cae44d20bac19b02e9151668683130a891bb636f8a4d15b51bae68682d71ab60cda373c6c70f9a085230dc1d503ae06b21a1c4631fcd071e68483430c3620bc0e3411b823634d408c46e5947628f40d746e180e606c2296cd090a5a071e6e781c68a4b34443208c250a491b767ec82af1fb51b6668682e505a91b5e6858c9b0f2a14d2369cf050e8a3c0a105cd13218e02dc10546cf96720a6c27446c99a1a073c18882d68d8b25ac0d946c39a1a0c4c06984d28d8307fc16482890986124235fcb41199231aa35ecd0d05d6071419b46bb95de2b72150c093054209b235cd0990d6f41e484146b387f6109420a86b28abb038417285b705a9148624383b9085d094e28b8521135208065fb8bec80170b242ae82531eea1ad4100800a84a7094c00546b584323d8232bd12d16a644ba164cf2703023ca20ffcd0f03fe195c6828625059118a63148d0e8c4f442c88486710c4e343a338c6711a091ace8d6826e8403080406b44cf8dbe1a7426746b18a1a13da357cd11163619ea356c6e30c72175a355cd0501ba0bac01f81148d53130c7b146a7999214e2027c04f001e00da352c47b08fa3482240c48108dd0cc66838d0b0d2e04441d0863b06611a8e2ac84750a711a8621586a308651a7e64d8b4d18d91a6624b8b1708710d9e1b3843f0a751a5678281571e050e0e1c18ba08d2311d423740f992be05f205fc0f9017e06ba071c0e301c22b72347c371090e10e2346c6df0dc606ba342c0590d091a266648b4118d91a1601f80368d07341439f861d0be636d428e45f38be63412280cd070e7a1a5c265419f9a222d3460a8c9b12f22e8c0cf85008d03341c0d98635069919ee6888c1d0c8207e406544d19a0e1cf434b84d08a1f143c27b46639a162d3464d8c150f1a198c5d0467997f60f6233bcd0d039e0c641694675981234521bccd09180e1e141bc4673896e065426d43539a2a0d4c0be8bf71a1d19c65848d0e8cdf20ac3c5881e870706445cc427d84fa0e0a336cd0d05d607141b5466b90561e2441346059a1e0c3c30281b28cd320ac3c4824a8ccf343c18781b312d21422308c6110a1119961d681b08c0f343418886068cc705c429a4661905606ca32fc9590a5509f6085810104f919768a491588cb73f6445a8fda8417432c0fbd0db21d904c60fb81310415196602186210229195e164804303fd195684190988ca73e1c4238f888ca30464018811484333e1c10c8f888c9f1e2c5d0816f1049193645c81b28187083c3ca80c28c973e1c4208f888c933ebc7db463d96b218f2323cfd911723f6a322c14d021e061231ec95d0a5518c611e823f035918be1188233035918b668884fd1be20b9a315cf8710723e22314d03f08ca4102313d10908fe442a311cd1516822fdc3c1836e8c33319c70a8c648187030c412448b9a22125c24583270c6a341a308cdad0a0d14663208d0687070e0c28c460f9a1622942f141639e0a3c0c0af81630361183627781ae8c17437c87846099a1a0c64303c1cf06ad0f7e18983de8c0b25a426b4603914e06ca300cfb71f9917fe32082d08bfb00040d745fb8cfa133a0b6c17d02da13722fccd0d06ae35b4269416782e2059c29a45f79a1e2fdc2fac96d018f136c06385088be7187439f83448be3343c3108c0709b5141628284f68bdf1ecc3e782571a1117b668380ed0bd70c4c0a045e99a0a1cf4342830c8b9f345414d85ce8a8f151c68545e78bba10ba2f2c58b1a15178e3c685348bc310ac05784c8825310ac09484c88bbf07540eb8248842b18540fd41939a160a7c0c982148bbb10ac05984c88bb7122c06a846e831b0c4416d40cb8a4a13f40c680ca8bb31a5c457852e8baf185c0fd4295807e05ca06dc3cf01b60b62055cd0b054202ac14a45d59a261a0464385d39a2625b42a845d183660c3c4bc85008b9f345426e84e912d21e0c0d945cd89d206640be45cb96762cf40d745c992be14aa2a3c697114e0f446eb853085372eac5d681b285331a4c2a3409d813a341210acd0b0532353414d41739a0a0be40b941bb807e037c0dd80368423084410a81b085b302c404682d88b8f342417c817b03d9171663b8b4118c511fe23f8b071a25170e1c6838f035916fe6d58d050086156457781150b73026468945b596922d2c0d745ad969225f4295455b999226ec56d455995f6343a2abd0f121e602dc86d90c5219515466898aef0309045e682811d1a82045a2a7d13b22950b0e898910d0585153687590fa8a4f432486c445ba15242f222ad07f212910a683f909a85830b04214444f9fbe3fd2224cfb31f91108e7d98fce856b0ad47d141f183e23dfa210cf671efd0a2e0f88f7884ab3d9c7bc4221800e11548554007800e112484b4007844209541458007208d0886110908084ab108412a85592019108620d85571fed106e20d85511fc1106e20d854f1f95106e20d854d1f69106e15a844f1f490ad614482b51f1d0a260f882891ef5) (ReplayFast.packedGroup 6 0x21247c447d38cea343a3e8cb991c162e6a3e5c68d0e551f2685290a701ea199219dc827104a017c19d839a8c1b00140d9451f8eae147c180860c8f5b0bf413082d68c1b0bf4269420f8c72083a148c31305210a8e042808b0f5a1de43c7860c853b0a8c14e8d208f8f26a457786a68f87216442d81ae8f8342940d290a68f7f098419747bd8daa084a277c79309dd1aee66489a90d751a7e428869e8f772d0466485688b47401c17e900481af168c06b87b91ef9035e06b8f948f733e1c7c48d771ee91ede85d90b9078228e4689460d8b6a18323c2cd150f0a25b43a8c4d51c1605f23a5c2e301da0714263453786ea31dc20344ad8e961d440d9415d81fe05740d7422986ea14dc6344175845212b40ba45bf9a1e135c2df85088e2f11d438b47b584c20b4a3d8cb390bb101be036806f081107264d48b37182e2fdc5f740d1839203423d7cd150a5237b4274404780a2015402380cc8f57343407082eb03bb34340ee836a8f53326c4288c790d110f7e1ef8d0c8f4f25740f5852a8f4b342c64d88510c1e180c29a47a3860200ac56d47a183f2207224fd0ed21de127c86b85268f3f30741ec46439a1a0b9414b841689c33424415878109c1017e321805f1a0d1e763ca8c1717311e6e04c82648f330f0451a8d128f13343417280e1082d17c6687895f0be1083e497820e8d8b03840768d050dce341a04ecd1518ee0a6c356809d0f021b12255c4ab095a03c2135c26b1a8a09b22b4ca350ad11e1e04b81b08f07290458b8ada8eff3f641558fda8817344c2048d4508151d9e2ba81e08ecb26e44dd83ea8c53343420b8d5505ad15a663b85d88ac315a42b08fd91fb63f447e28d851f85179e68a8c7902f9147628e810b0a450b6e172823505b5069e0be81a709d9115e61284568bb3318c6f48c6a8b432e0c68584b905362e242ec42c78b16179a0cdc2c703350a4e16385a084b3096414945a381ae3e5a0cdc19b0b4510660cd9140857b106487590fe85770aec31482bd21191bbe15d90888dd30aec843441988321bba162d103058903c607887668d9b03bc3668d06860303bc3748d0685fb0bf46848301122e34122e8c5d11a211d3605287648e5f25d43a6455f813e157a37ac2370de91b3e68682e50c5e134a356c6cf1a2906362de82e501c2073c0c64685890e125c24a877f1a0d04ce3d886ac804b04cc012812b022d034606886848c7b269c31e448b890e122a2d6ca470b590c8e682847506451b9e4d686e68e0b292c38243cf8e5e343211fc23f01e20f3c1ae4421859210823bfcaf30d962b82347c3b90d1d1df64dd89b9035d1dde64c8c6a8eeb12ac25681ac8a0f1874283477392da321c535477192da343a3b7d10105891db6320881c8ecb1d9468a476b842631823b4cb4118ee31aa3b3c0f303591d9614d87830a511d8e3bd84ee8dcf18e4373475f870606ca225c67f0895123e247846e81cb039407481ac8ebb25b42f844bf897e16823adc9a91a1d0ad63a483951a41086614482b5092208647ba4047808e012c1344759a1da1cee37790fd0831117e39d845e80ab015402e826880a3014402b82688eaf34141868da90689198641786608d37295c52c817c82b3008400f8f051e06058c0ac8d050da6341a2f2c69b15ba2bcc2f2474f93662c6c56d4395a14a0e54853474d8b96256c2954749a14e42941d8854d9a22107468743b5a14a36448534395872a0ed468842c38a9a0b0a34dca39077a344a2f2c3bd1a25009e4d5802689fb344458d864109f916ee2dd8d0c8993341c58d84c882af055c3ad8d048a67342c34d88b90a62374c29941c38d2e17920a3cd070626051a0dfc1bf038606b208dc11b1a09137e6848621122e137a03ac07503611d0e7e68fe28e8303c42e146579a0a3b6432b46ff9636341a36dc6db0dfd1cee5778d0e8e732b946e28ada8e6f345463c84dc82f30a7c0bc47358ade1592399cd0508ea341406f82948e6334543c0817c88a73fa42298fc31f991cbe16b8d5106ad1cb614d8ba08e57290458b84c48e53089c19f41439a2207f46c48142893b127468346bb946a1aea393c1ad052e00da309c63f0f62184c0fd47258cb6191c0d942f39a16164c179470b81ca06d2089cd0905d607ba01ac70b15b500ce0198035022506d605781b48e47066c89f471f81661c6a2dccaef0b721c7a390c099032d154604c809b0aa11c7e2ac8aef080d1c760c084d48e3710d46c4843288cb119468747199a26102c6a084048e2f156456e47118e22345238ac21d06e21c4e5d18dd51739027668a8c7716721c4204dc09b01391c462948dcf09b91c3e550829b000611340d8442d9a262bbc216470d930214aa385c9b508251c165a486fc8e0705ec17c82648dff2be456e46fd934a172233ccc17045f26a433c40f99a2a06bc2da80f8828315645778402809308bc0248140833b1424063819c8def343c4b68bf70a1217dc0cec19d03651bd664d8c608cdb34342de80e10cd9088e1dc80e1090e1a4210dcf871f12086c11181b086971cf41a546f399360f6a378caf915bd018e132806304d11a56320825c82a7054c0aa8d208caf04c413c86951dd9100668984011b26100a313cd13077a167e2b784028ae307440d9455f8b6a172225fc6270b3d0b0e32b862705851066313841885930b2425f42c18c520b02149c6290525)) (q (ReplayFast.packedGroup 6 0x343411a87f48547028443282a28577021c04f872e854f15b415d4217842e0aea0ffc21703fd05160a282a6850f0514143404d809a128a3a6c04d21a1180e02690ce81af035c411427b9ffe09ea2cbcf930c050d1665285971a150cee1a28d048497092c19d474b933e1fc231ec82d1a25127e24f8d1287bf0c041ef455f8b7a1d2a212c0ad0e990bde043855e831b089c0c6423b909a08ea067c2f71a0902be06780ae841728ec31e41838302060a0aec42504150306060815c911718cc12e48819e0a3c0c44081628837060444542c188360b02447c18104c9222e68a8bf712da05f23f2cd0d05c61f92443c6d10daa06ba412cd0d05c608d416b449b8f22126a248c491084500a666489a9162e00a2120cd0d0b6e090432b41f783ee0b123c7d0af10490d161a58397068913f618784fc8d4324bc3c743f58a7610e4350849707e9183e782815b1e0508064d48cc9168208022a3c5470c1e06ca442c1d10f91113e22782c091072fdc3fb4881800a12b20fac1f5030205f243fcbab12f22e8a437c4192299113e42b844e84333b5c7b1886f0922001410c487d92fe149243dc21d086121e6686829704ad0cae189832a90ef2bbc4d48adc8f1f1e3c3b148698772048429f44b18772048421c44af9a1a08d425884af10d111467fe827a889b114422647ed93662d043f648719f22180a437ced71a0a3d8c684849101de18ac1f8481184922042435c35b1f1121a6078841690c742b4412486186021aea122c2450535217e12a84908a8b2bbc29c41b59a1a034c2a240e781ce06d242ec2671ac209a242cc4911f71215e248844890ab0ee4429c32906f91136550844c871307e41c4484fa15a2094865484b84e609d421743ada14a0eb4853482d98ee20b2327c96d1011030e061864e8e4b209c002872490533e1c7c4821b039a20a23acd0db0eb10df621c843506c60df212ccff904b1212619c8d06908f26cc3f6475f966e0802327c64f0ebd211630e84b6893f25b463b8644834306840a64425a19a436c24f842521d907ee31d81fa898f034c17284c6800f41e4003445b88aa116a420c0e101a60c043a78d068317063c0c5814c907f26a45f741938326018237ac235044e1bd468544578c82115a41dc31301da0d5a148c2911a15197e4ba865e8c133434076860885bb0c2416e82d687bf1b2c1ef8d068d033dd43404839846e105c1718d0c84771f143c7823a8d030a2c34046b387f21aca418cbf713422fba340c4910d5203ba268c4d10d0120b64b68184905734544b588168693165c2c58348905320e442081b282eb05ec0ba48279fb20aac7ed481b85362e8c1c889790f1a06ca3dbc78d07210b7e0e681b2806f0b7c686400f801e00da16fc2df060e0b5a31fc9a90f9a18fa31bc30f0c6d085631d82148e270c241b546c194562c4c5714425816e431220ac4250829086640d871281df206c07782188b03206c07786c088b71edc22d44a38f6e1602213c7b7084d07c607781f0851703bc145441b81de206c20d428981de0a22098c0ef0261124640d849087f7206c251400b9036002c7d58fc0828b05141fd4415828a1052412c7b7217d208e40d8fa88c07206c7d3404d8f6e430201bc04d006d08864528602800f206c3db80ef000e116c1da82208d6705140ed86b288030dd440e84008ceb20743eb41ef8cea07ba410cbf71a1d207663b80991a251fee3bd85e68d2b341c58d869488a725b43fd43b5a11e0ed48484145828a46546529196828b0514685430d9fa6114a17bc30d1b560bda155c2af055606c240dcf9d046e3e7a1a1cd0b1f8a3f441a14237846e3432406c47f1a1d2016402880d07052066391914c880b26bc4da81ae83330ca420241918332064240bcd1517561372072cd0d062603942694815889e0b02044c0b1077e0222309c6d5136a184a388cd1517561c4221bc4371a9a10e2389c0ef0986342410d81590431195e686831301da17e213ccf051e061d543a98d2283cf03bc13c865681df3b0476181e701de341a0ccc18b03321c4a148c0b30521204e374909c832302e405381910e260a6c68a4191832220246874811835a02c421748099a2a2fdc26e47ff87d210e23fec2970a9109e613c81310da63bba3fdcd1315de0532099c9ab02651fe65f58dff17d11fde60b8b3717d11fd62db87888fe706040be45719a1a0b8c6868235040d11362268a9b0ae118fe31f86d504291fc61808af90db62b9c07686fe8fdf09647f18ff88fdb33241bd8d0f17ee34523f5c3bb03591fa668682350b6e18a23f3c68d0e9d10c62178d9308610cae68682e306551f863f08c608e77082c39d47e5844e1baa2d1c44514d509662d182588583168c160427b8b4609ea2b6c5a30ad9085e2d18216800f168c00342218b4608823f1cc9b0f391f866f28c6a85e71b2c57c8ae6847b0bcc11e8d0a8fbf0dd463545718ae206c233ac6751a1d1f7660e81f917dd1f6e0708d048197344458d80ca8f7b385457c813f0f7a2b723eccd0d046a0b94314456b8ad607822e6c78f09350f061e08a391a2505c63d785cd02e206ca31bcd11064e18dc2e84139963604e23d0cd05160a188429147638142022c32087a084772d143b140af84760f5405783c68c933f9c22984a10c91043e0878a5314a206723ebc37518f20992364cd0d0d92354430347d59f0e) (q (ReplayFast.packedGroup 6 0x71432441d99b3e1912054c0e10901025604a80a8836f2934267416f87a60d3a0a4c8b9055503461c580d0828f021c2b64105803a006410d401f8046007c10d40e7949a17ea072cd1517ee2cdc6898aef03d625b43278bad0299032e60a883081830dd463c881d0e0502c668688b71a1e0e1c688838f071a1174235846708da26f416880c10b1622dc1c3838f071a34343188d0f08ba11ac233846d137a02c41c38d11071e0e3422e846b08da26f427584b5115a2044683821d112502c62b280cb0c3602c411f843501360fcc0cb8d14819718c468888ad06ae341c13086411636149410e897f10220b1c0e5868c818303943208b1b0a4a08744bf814904c2039c31886071a2230943208b1b0a4a25fc0a482610626032c1a28593020a1b7c3718ad315b203042074105820618dc3c5881f02de2f6c1c840cb9a222c6c065832d0d1a040a073c811085e072c34685dc81cb22dc1c38d11184a11b4235838f071a343431886071a1e117423389bd1a0e0b3c059831301ce22b432b80e50bda051c04d81d91a120bf402f8105073e341457c86210a3e148c0ab8761158e17420a4c63106ae17e4269861b1a120bf40db80b1047e0cd41e286cf04be096c1278d131a0a1b2c0a442d19a222c4c2ff82d11a0e017c05985ea80f334441c98079064d22de68789bd1992223c68a48b380560bca447cb41114100be1d2802f07350ff664d83fc90bf345459c8c790b9d1e9e3d38d0e8eaf2ce43bb473d8e7a1d5a104c78104111a06340885e867b344419e8d3d07490fb623283ed111e05f225ecd070e7a040425e48af85fa134a359d159230a1aca3d5cd0d0b7a1eaa3b3c4fb0ecd21ce68a8b41114921b6439886d019d145650785148d5b1e0435645a7870e34420f1c1e503c604520f0c5a703c1135e6d584d6915b0c4c3188356888706cc0d28844812f025c221840691572fdc687408f811e1c2a454c497090e1312123cd11090e091a452c3750ade31a2451c22705c60d02450cbf706f513f6688899f09f9227e25984b50aaa21e242fcf751a123d84261885e8f370b942b782350f35227611a856f00c51c364af870c899f219c267433582660cd40d7489b9a0a2be434147d18b6634323cfcb391a2908be60b8b4d045d114e61287d08427084c5fd879e833b344c6878aef1a2a31dc6038453093e06723bcc46502fa1de468a489987520a7244bc0990e0610723ffc2f90f35152e19081af0056152a20ec0eb08391ea601587a88ff308744be843086ef343c4b68d0f17ee0dda1a7c4b3069d19263e78c170ff10d0e7db83431fa61922378c9a90de1175e1ee87fe829f06bc34685d68153110c054814f019919c602f8641048d193e3278d14891f11d424741c1960a0702283ca0f0a0d17566898a370ba911e623c86708b9325fc2e4488180563324631421b8436130c68443c187820ee429c402995f22904014482b86521c623d0c7cd005509c61388bee8f0b30f462083908d87343417282270d851dfe3bf888089d313a468a46659a1e301c37f439d829e0bbc1b2c3b706ca0e722c2cc770b6a318a1dbc3b70cc913be19084ee891b12342c284c08ef3301c687475d9a2a25ac38847539a2a1de459e817c875f05e41d7829c883b03440d643ad912e053207ac863083a0eb407a882710291cc678287531e05139641784e4833b343c4b68c770dfe067430b85b50e6117d62fa8d0e8c23343c582875d1a1d13a66438610888f345414d84e91056111a308cd15180e1e12023c179008e06c21e8cb050c42107a1b7cc7707a1099e68a8c070ef22d2c1b741498292099c04d87a0862f343c4d5831685eb348414e82f504d10e9e687839b074e267c50882a98c22343a0fec2ad055206c20aac155094d024e036807103f9011e04980468b07160c69048979a1e380c51b81eb004e0c5a122cba71752091241acc8710692256036807103511d0e7db874304b110b6086842c863316cc069831888df121c2374319839e0c6416d448b941e122a306cc671c26318a13dcfe304f50aae45a860d05551d163a2811e8ee342c402646ff8ee2136a1c1c3a10a6a041c1c146dd8c8e1b7436344af9a1a16dc17184ae87072e841c181670365176631786428a331464264448181a61bfa0adcd071dde056a1e8c5b50bb109be34b83d0828b0514137447188e21202322c4b5096619122ffcd11164617fa3f2c6410205191668680f10ae10c4610e8a7108710536322819d0299039e1c680e70b850b1668683110fc905760ae82c4891f035424747ab9a1a07143d5489396361492448c6ef2139221644287c08c6f18dc688486b9a1a0714251484d8972348c5fe84ec906f172c37e81ae85830b040d9415b9f86342c7d78f751ec63b5c0f3825502b634120e0c687151e29aa0bac1c102e908662b783bd0071056e10c844902b51076842907908391bfe18086fe906b06bc2e5877b8ef605f2416cd0d038a15c46aa88248dff1bfc57142bf8f2a0e0a143c287057d061633f81848cb73c142568f02858320d441b8d2282b7205432d86dd05823c1478183f102b600144134823826209523fad0b10c051fc62b7809904d11e9e83c841c8e5f0ef40908434843f3e1c10f8f88883b10a4431878f083a424422a42c19ec6342440a82c10c8e1b1e4358f868adb269405087a6842b268c36382148947) (ReplayFast.packedGroup 6 0x1db668a896d10691d9e4488602876b420c1da475590b2124213dcfb704f51ba60e8854c876b1ba41da47519a2a321c51b81eb06e61dea212c0a5015a02ec212465f8ab211d457245ad933a16b22a0c65f0a811d3651a8c6c8a833dd47768d051dae1b4c1458540889f342c7e28463089d180e35c86028e87118c3a1474788c61fba2cfc0990b3d1bfe682811d0d02010c37f451d8d961caa287c1cf0a1d05de687851d02ed10a684284288e6b3454688825f1a1d1c9664d845286bb0efc3f5422b84560d72390c44910ae056436344d39a1a0cdc6b984d28b5b257c2d64597960a18f22a0c8591f123e1c6838eed0a82165a38ec7c11a1d15363e4854c8deb1dc4126804c8a17079c2858f628cbf3dd437a42df85be215a1dac7f50c0609361da909880b3341c02c824c830b344c51e81848c4b009c32f81ae809f075c027459790b21aa421042558c4a343a0f3c1e710e2165c3dc82548933026424c46459936191238cc4910fde096423187028e1b101c32886e0891f341c77686d305150b165878aeb15cd06e60dc82c48767123c68743af875e0ecc0bc43af91320eba1bcc90f06f113c631b84f08e073f0c42b44b79a1e188457c84b684f73f3413d4131826221c42cb87b910451bd63678f7d0b2e142c7b18822853328f414c41f18d9e07c2301d0b30c051bc6859874c809b42cc02646efa1621d32284c6ef0a111ba6377909e88471ba428442599fca096206bc0d71f75002e06b800a81df03bc211444981de1122210c0ef1f71079e0f384208593079c1644131826210821c4c0850142022c60b83888333066468946498b7a177c2374041837201020a0cb5b02810a1e1c382868abb1924686433986723432221cc770ab90c7618e844281972cdc06544c185fe1302047c3bf011d0aae43282aa81eb03d4687413784c210ac09b84ca84b7269451f825a88cf00ac2334579999226a457c802b0a710bae17585788db733244d48be48d9f04c416446c39a163f1423185e28747343417183a28d5b30543af469d9e0a1d5478146819a0a203408c4239813215bc11c87028bcf34545fb85e6821b0264381410182020434298467798ee34520d5c1ab0971194e68680d30ced109668a8c791672217c0d98ded0849147668286210a3905b60b6814c84bf267c525825e88a71e54229445590c61e3c1da84548c0b341c36f869d0a310bee6878c070c0907862ba82fb08e607820b5cb1b02d5193e25485b3046a148a324c5bd0f110cfe04c833e8c8f3274322c3eb18c10a1e2de8222828b0a1c2e081448c6f22d41528d0a8a470ef4291422f999208ba318c50920f21ba21d5c3ab113112062408d0c878f18bc1e3433983720ce2303cb4d0de915e60e281dc87370da428b83850735142e7ba84c30c0d140e281850b1a4115de58d86ec827f2be409f42a18542112221dc5eb08750f961f283e304c905063e28cc9107d01ae3fd8d1480d301ac03481408a1315dc2bc83b5213900766898351003909560f3825489af343c18788450ccd0076011801d1056344a21ccd1512d22eac284424f849e283c30e84d680db01b403984388c2f1074688460f90fa3442303cf7d10e110fe036843e8a13142468a45ff96a6305c5f745dd9a26048438c4433813209a43f887de87eb10e421985dd0a760fd468345dd892e177468545fb81361c822fcc307062a34822f6c7511a2917ae11b82d6844b08944198d088bc73f447f345c997762ef469145a78c1e1c922ccc6cd09d2381c37845859352228221acbf71a1d0176025805d0869160e59b8c17174113b62768d148b0330743b6440198ee100221bc483087a10da2bdc7af1a1d0b7e3ea82de8adb0a0c10c455d86ea207420142919a16162c148424593521d7a0d5c1ab0e8e09122aac4931a4114f65fb883e85330a6404e45238b0e1cd2276c1810e3a383c27642439a2a2ce44b48243102e06043eb451f9a0e0a6c122888a8a27345459b829b036625a4404441b84d209b41ba841a8a1313746e884ec8a0f017c12e44ef80561d2a275c48710a908a61a2822889d326a436d43c9933e0f22108cd0b116a178a089c21d06e21f8a020c1b10422010408944d79bda12da064c10304ba03240d944cf8d1a009c56f44c188fa1d9a1d0cd0d0b6620b2083c535020e0e8224cc4750cb10f461e88d0e891f185c33243799a1218841bc42f18c6620bc178448d862a144c24642df8ca60b7c10d4481846a1572235cc1510fd10fe21f843288cf2c6c4cf82f2844306cc11088b5046a1fc20ccc0630331117604c889c88871264260443b993631a2207ca350b090fce6878aef0dfd0c8e3ed832287df1ab40d9439f8b620e1c1cf43ed8132099433a856f18d50f1668686c31ae606d21d6c371092a10ea1cfc3c3091d0e7668784d70a110e4e2bd8582828f08745aa8146848f169c12342a183ce1a0209ec22705ca0a82077c58101de3422084c13d021214ba1c8c4630c8e342a0becb530aaa14f468a8c7712da28d40be84b50aaa12cc3e887fd1a1905f668484e9180e05f42a8818104ca0b94686435785fa105a1a7cd0b194a166219ac3ad1a250cb64268d1481cb039468742d187de0fb2167c39d1a210b1e2218d0e829f009c0a742139342084a155c08509dd03d607a8d10812f025c689425f9676172212dcb3b0e19093e2838d0e847f))))) (q (q (q (ReplayFast.packedGroup 6 0x15f21d1cd151a0a2be43418c790b9d09be15f80ad1a0a09bc6838d0f1a1a0e8c2d880ed0ae10e8e1bc8d1484df02b46858851125e1e541378d0f1a0a1b2c44d8d1517ee217a1bcc3791a110e2e0fc81c8857f0afc68a42c7935218b215fcd0f166e1612056cd0f1a2a02b459b85bb0b0a16cc686423f966e343c5fb87950f3a0afc396821d014a0b1c19e41d98c6e19320e1cbad0f6d06f66898a35075d048e12881bc815b34545a080ad1a1e2fdc2488d0515f226a41c581231a1a193c29186db0f9e12ba091c491015a343c68a8cc91352070c0ec81228387343c2488d0d015a34545fb8b41047e15bc1d184690aca0d140e1878b175a160a0e1c491015a34546878d0d05c62fdc5a0823f0fd2341c68283a30d9a26a42348af90ade113c10c8565104a09840e1438b9a1e344c4b68a3518ee05b21c1cd0708d613420e1cc17038508466828d070da63bb476b8449045e3d8a0b8cd051a0e1b4c7768ed71f6e07c41c540ad815a343c4d48d151992223a056cd05092215c4366831f04c20e846838d0d1a1e26a457c8d1517ee0b8c66486bb16821a9c01e813f0bca344c62f8c4318a215bc22780ad043207e42ff40ad9a160e0c3c680ad042214d40c081708707341457c89a90d4e31446218c5f199200f468585130172041c0808793067618542bc41c39a161e541a282bf1a0e10340d98383038614044328c4507ae18e407c88b9030209aa227cd0f1a2a000c2f985f5018e026c23281988423342c2b7826b04ca026c0db844f042112f68a3814b0cb902ae00c80aa892334241178d0e8327316429940ab9a1600840558d6503250b7616e8d0c891f1dec0fe82b4850b09dc142826a873b18d428a436581d233243a5433988ca0e72074c0e91a190126688804906ca06c207ad09104b2195407a40e985c60ce202cc0e900b1121606b855680a301440d84007800e149a233c08501061b5423b43999a1624bc3ca83990c660e0a227c86518be316423b4159a106424484c815887e33ebc3d38863004602ec22740079eea001a150c7f50c06008c3bd88270fdd083e0fc820e82b33ebc76b8d0510c603d405d82a107e20564374444f9052113a210ced7091e34120abc6b70de9001e22d80230ef602ec4148827000e3c14781815902ae2212208ccc908cd0a2e7d78ed70a163edc7e18fcd1eea0a2c68243f5984a19ba145c28b0ba90cae664860685cf0cac686428b85161fbc17385a687b3098422b43d19a1e25b460383d086bf456c2b0424f9a16118c7e28faf1dae341422788150c56112439080b907e1084e6688a410c8e0fac70785aa840730745a089b3199208065fc83d881df175435a84910d5203ba0bbcd151a22343c0bb8c1d040105de6878d0d1a2a3444682824f044e05dc68384110406084c10342039a0a343c6888177133e2be468a8d09180e188425e8673090a19843c08202842730745fb8cc90c7e13ba0bbcd0d049e089c6888d0f133e341457c8d15062605dc171855f063e134c2e086cd027e00f41af4177849e34341138d111a1e341468a8d090426341468486131a1e18846038d0d0626267c57c85bd01da108426988af0f9e137c270817686bf2fdc5a087dc82ef0d7c3688176849f34446878d051a1617c46878d0d1a2a3444682824f05c60fd468685bd049e0b8c0e286291a1e343468a8d111a0a30745fb8cc90c7e0504015860687eb30745fb8cc90c7e16fc0a083f48b7f343c4cf8c1d17ee332431f8141027e00ac0d7873912be1c144ee85be8be3341c274cb1b133e3074664863f0d4222ca1fac02b09d1093e6858d111a1e267c68a8d0515f2093c6848c070c42184c2f88673066606cc330878104050db61dc86cd03c207142de81750956164c3a080f106da0fd4220843d04a2140c27b44bd9a0a341c32086cb163612f2199c2a30665081e68682e3040d1ad63a385d4897b341c68284bd0e7913be0a084ee8d671e546128641125e0e62199c333035d084e309899f199204fc109462d98b61ef22eacfc31f9a342c3f786dd0e31142e164850a8a87292c2a145ab9482327430c459f982e34545a08c7917ee07240a087cd0056220442d87c3106e257c68a873718f22e0c635427197f209c22cbd15b227a45242b0c5610d65119e31f846685c30b843894595803a06c2268cb1b0d961342090cd1302421a9420445638d1a13120f8c1310d6a07c215ed0ed0579106620c914e8ac31c8c2d5400b8016158a1fdc3fb0ac5155e005856083b746140ed4415a30a10520d1cadb03462b720fac62d03e901060208d08849f093c687426f84de342a073c6d101cd15062cf8d12875f165c68943ab87560eba210c83b1a190e2e2a08d06809f0e2c02741b983723432077c42101dd078627d81e08557022c155442183ce108226bc2e5093107c60f8887089ab109c2ca448595f2135a1e4c55908ea0f220b3c16709a90b7e16f881482ab12140aa43739a1e34542ea8d1312da321c5778bf706e61d440b6424da1ae155c12690de8b37435c2cd858d21be02dc86283b4849b1bbc12686f085cf3c143b08f0283eb0c9c173849710f507be0f781f48a9b3f6c31b8fd88047008c010854c817702e405d871c8ef7006400d854c8ee30ef4194871a84df229c137457d8afa1592312cbaf0f5d07ae0f58624892312443a3445588aa432a0dec3870379) (ReplayFast.packedGroup 6 0xb60168c60808b33245a08c60800f001c684822f1a1d00de664807e805b383c63340299a2631dc25240079a0a001c6888d0f005205dc09c8d071a1a0d944cf8a4d149634546648b4117ee1f72003ccc91a1e341400380290a3a341c6868185038a00b468682e3030a0714682806b0052001c687851d1a0e18a452084671a2a084c4d2870514fa1ce2016cd0b0b320b9a003c0291a1a06140e28d051a1e2be468a80371992001c68582e70d9a00f40784007a2723fc4067802d1a2a01ac6868185038a00dc66490d7005234146878af9000e0b9c366803d01e1001e68a8d0f1a0a082c7d78ed70a163edc7e18fcd20f20b2424281ff01ae0d0c22884231a2a2ce42b490c7084e344c05b858d21f212fc0a58d0f2122204c150860b0ede001c68a8d051a1e2be4365803d01e1001e777828b02b21cec89e841906be08bc2a78f6302b6001c16140379a2a341468380290d9633246878af9007a03c2016c0291a0a343c57c8d15199200b407486cd007a03c2016cd0f199200a46828af91a2a341c365803d01e100a668a8d051a1e00a46888d0d05c606140e285bd0c52341c5fb80ac80533fc483c8ed70592033c7d7848503fe035c0c28d0d0b7a039c18684510846341417181c50c52341c3698eed042a11b423486cd0dd634540358d0f19922d045fb802921ae02047ba86c5015a108484880ef1026420c0ab90990b36052c33c8c171ec60504015802d1a1e033c68a8bf7010234340c282e3038a1bac2de86291a0a0854366846108da341c0148c1702821b145a089a9199211a41308671016a342c01b831501e500b68a3802d1a0e343c68289a900d6332468a8bf7182e050401582f3163e0b140148b4104c21e5404d86f3193602d43f1858318e218cc2d0402d9a16093c1f88037062a093407281e1016e0d04089845b219a057486d819b0b4a048c6878bf71682332457c837718ee25b41a482550fe607bc27581ed005a011407a4123a18e149c15e886f22b6076c0a2841507f212f489c913c81cb343c4d48d1318ee039207ac4cd028502d66838d0f1a0a01ac01582f3163e0b1457c8d150f2a1bcc1fe8501103e0dd46388c6f0576113c16040819a1e033c68682e3030a07142de86291a0e01ac682802921ae34545fb8b4113523fc483c8ed705923ebc24281ff01ae039c186845108460854236846908c21164375826103720c2418d8d0b1f8644e43dd8fcd1a26431c0f080b7084e044c2c680f51a26078428b8d0d05c60714375831b061216f43148d07042a1b3413083710246020421e817f10d202d41d284a700be2c6c09440f59936084412c83b50c160a4c07a81c3070503d66878faf0422326c6838d150296451c68280290f76344c05b90c721ae26a46648af920f2424407a90cb21b605c440c835f229244f415e852708b620541c88c17047d06166878d15199226a4447417f9a2610f41d883390815044e011877b056a123c2b9826b10ba05fc3c3409b8226026a079c6c501e62be41c3848706e2164c338817510220e241b680011a2606bc63b896d0dca19fc0c285a30d1d026e147848704ee0a340fb85210f32344c1d7809b0835048e68685bd070e071410a84ab0d6213e427d82e30dd60dc424382dd0636048c2bf84b0842b34342de82068417097c07841f7851a0a3c21741f58f8a126a0e0ccc90b09033e687806b1992167a056cc1d0282104203fc9a907fe0f0434c406b9992343c68280ad038201fc0358d111a1e033c03f806b1a22343c68282c7108d07061bc8d14819f341409c83a11a0d01fe0568d0f1a0a01fc1bc8d1480ff02b4687842500d6343c68889a11a1e02b403581f700fe0904686858b0382345459c8735038a34546888d070c82309468280cb17ee1f140fc8439072e19f41a580cf05fa1bac1308137099607d4349830e8383343c0568d050382345203fcd1100fe34520fbc20b1a0a343c0568d1506f20854687806b1a2234140fb84e91a1508561d08d068417343c0358d111342223c68a41f7815a01ac6888d0f1a0a07dc6858d111a1a16dc3048d07125e343c68a84250416343c68a81c11a1a16dc254852284171c9439a8795081a25e43d2834b0c3a0e7440182150b9a06ba0fbc9a1111e34520e0cd130d1606f20b8d0d7016e07da073ced71f6e05c4304850a80ff2684356406b80d601fc0568c7d146a34146878b050d1634544b6877303823454687862313521bda035c07f01ce02b46878d15146a34143428b050d1618f41de8773088a162c38d842b0e3e341c1888425167225b46828b050d162fdc10585e700d610e41cb833b06961854436844b0ed9039e03f8a35015a31f434f8d0a80ff345415f87d101ce3414687807f15f202b46868379038a0f7c01e80f19352072409f81f881cf345468789a900fe343c68280ad1a1a0afc1bc81c516822fdc07383a11a0d039e68588511a1a16cc6828af90d96226c29c8c5110be10e42a387ad0bd101fe15f80ad1a1e34142d8826f00fe341c32b83791a2901fe68a826f057e34140568d0d091a343c3738d13078616c45a0837917ee071401b846b15f2121c1ef80f10b16020403f84370e5e087421587050f86072407381f881e30bb425a84b3074603c41ab446b9a0a00a468742ed838a12341c383c30b6211ac12885051a4211cc176856a86af0d5c2f4446b8ace)) (q (ReplayFast.packedGroup 6 0x3ec0b2829b01721e2c0b087850af502e668880cf0b66001c11a82e51a0e190405280fb02ca028c0d98d071a22309405c84fd1a1d05966838b1b02060c0420b40a59a22033c0e282031a11028e6838d11014a028c61284fd1a1d03ee13083ce81ab0c0436c40cf9992033c5fb8d0e819f34444d98b3706f502ee203865100aa1b8202bcd1500ae2fdc68740579a1e015c003823501c216dc2f789a90fed02ce51a8028814f213c05d80ce80af001c040823505ca038405380b31a260f0c2b784750fe2026422e832303ea015c38640b39a2a02cc688838702da001c07080d51a0e16dc1e6846f050e31dc6878bf71a2a343c4b685ed08f221ac684813303f61d4c56689a515ae009c25d80fb053102ce00380b31a1221aa059c18b0b6e34540ca8c7702ca0354683816d01661acc6858b3904321d7451a81b3163605fa0cac0d51a0e062c00384b3032a001c43541959a121acc68580db0c36128a0b2c0d51a0e062c32080b302ca001c2db823501c217ba0b2cc1d02c9062e003848082db001c240816d000e03842db82350bdd05b606a8d07016605b41788d0882db001c43540b3800e03842db80ec814f001c07080d51a0e16dc0c58d11163603b468a80b301aa341c0c58d110c6a029c052800702da0d320c5cd1501aa341c059873f000e03842db80ed0c6605b412e828715562b0c2fb8d1282db1bec251886b02d2071a059cd1501663424003886a816716dc00380e1016603b6130832e8167001c435819501da001c10980b301da344c0b681950536001c06a86610482344c5798d070d96062c6898c7683170b340c5867f0e02097434a805f0c72203c40382470b962e7a059c1d9048a02cc6038d0e848b344c5798241059a31da120cacd0c21076638387090a5906560768194837b0a940ec8d0a832b344c3438d0f037905b6561861081db001c040823505ca0354683879b0fe206041438d11163619040768007050e344461280d51a0e190458d864f167225e443f84ff032a30f438840ed81da1b2c08140ed853619840d9878b09e103560038d0f01aa34542db80ed046a17bc4d4888281ab03540b641679a2a1e040b341fb9a1e345460385ed0ea61e0419a40d59a1e34541208c07079a02041728d1303ea15bc23a839f0132117423284071a220f2c03982ef01a905b668789a9146a345463b8d0f0482301c17280ed03f62ce40b641fb9a1e25b460381fa8483342443542138f9e128a0fdc5510cb20fca0e5cd0f1352084a032c06500ee01ec690414f81821d5a09fcb391992305c3be82008197342c2318fc51f5e1b3c06b86c303f500d60e5824f006a1a3412f8d0e806b09041278cc9006a29343a74035849e09046648b1b039600d42098a4b0c76343c12281cb080a093c09f8043019607540a784d90b8d093e6858d070789091668582451a0e0f12126c30109a5092658d825f0ac509163e681cb0482332412286df149a1d3a122c54b035e257c68740cb8482342c17281d50462072c2638d071636032c20b8cc913661f343d140cb9a1e3324065424183aa08c42ae423f946a1f1a04ecc0705e2027211ec38b1a1d07be0f7800684771e7c452408f81a6023a03ac33d005e01d2111caf90d0107ee098827a82db11e423a816d1a2504fe0d7868d03f504ee4278158826b1ce432f8114804b0b940d68727004a04ec09a813f0ff21bf2086c08104620432109cd1315de05b2108c99f1992052a054c99f146a2bbc054420f8b521302105c54d0efd05b668a8d0f12da05b2046c38f071a18bc2e18249011a1c2a0f3c1e70c0207bc7d7400b8016155c2508faf01ad0466398869d04f217245dc865a81ab035423a81188413098426941ff8fa215220fbc5590d46038c42441f59a2611d42a041f181320bfc2ba826883df020468641ed84c20c4c36b41719a0e05c425c41e181023432026c6b90099033e83c80ce83b7038426b40b18162088a0bfcd070c8205fc55b827c830b0e1c324408f811e0612064cd1116361904307852512f21a34064416b95de05aa064cd11064e0fd406441c38b661f64057861a83830f5416c40818102332468789a91a2a0dcc3e681c883730c043958d0682bb057468440f5982e0912040cd151992343c5fb81c9166e1f143e680f51a1e33240e487b31a121f3c4d48c170ebe02042d9889f043103d607a8c7900561c142a1895f0d7e2e0c43a8b7883372c6c3d182568103342c6878cc91a2a07243e68080830b186c20b417f9a0e2c6c3f241778d3212720b8cb0f0a3d057630f84e482b70f146834159a1ae02dc3ac41579a1e344c51a8267004e0672090c0990bba15cc09040f99a2a301c151813301f1052e51a8544828b342c49786d6827f221c09f84768287343417181c50c5104a630d81dc81df1b9c5fb81410af102ee01180bb01de0b7a091ccc90fcd044e8a380f28013325400440f5969a31e40fa87c3110103ce4378d152272052c2cb40f18eaa1d1c381825881df008c3bd882681d3305c10740e79f8a342c231800a81cb2d3442340cf88521152059cd090cc208240d9404d809a163202ccd071a160c4c2c480b3075a016411e82e8816b3e1c7c4821f06fd02b66378c8f18d5026e0f8850a80b30164683408184761ea203fd0d7016e182a003cd0f1a2a001c6868cc917ee07241958c1702821e82035cb410381) (q (ReplayFast.packedGroup 6 0x3e1c41e8225030205ec0f287f30a520a5c3218c031752047c2d780b502a6074c6838009065900d613581bd00ce0d142618d09041e071468a80650d7a0b5c14b85af016a01741408437006a3442033cd07078a18a40aa82b30b5e05ac1a7405d9a161e54497805c80cb0d1413082751a161e5402ec6970a5d002661180088043344c01b857306ea130c684820f038a041400f832902ca020468a8b39004a0264171821f1f123e1c1128065006e0dd42618d091a26083c0e28105003e0ca468a8b39004a0b8c10f8f891f0e089401084c31a12071401b8d0f1a2615cc1078105003e0ca468a8b39004a026410f8f891f0e0894315864b07ee017424b811d1a22267c612825f0ba2073410d806f0a76341c2ae86ed17ee1f72010c40b024216bc0338d1308f6130c68482e3038a083c04080991f123e1c112864b004200141ad81bd0c52040c18f8d071a16098434b879507ad019e10d882902f2012c0b6819080cb09ac0c0817b03ca01942b983750986342410781c51a2a2ce4171821f1f123e1c112847b0d4a343c2d787af175620a403383750876190c03e83610bad019e68585f9063d019620484650a522eac414806f06a201b4687853b052e047468381731a22157409c403789863424689820f020a007c194802501320204171821f1f123e1c112810d04d2101c0cc847508f6156468780370b5e1a9414e81fd00ee0ac46858351087e326c3ca82970856082429740378986342410781c5020a007c19482e31f123e1c1128037038a004443c4037840e1764314831f0602019c6838065006d0176036805d043505960128d130102130c68482e3043e3e247c38225046a15bc3cd819303be345423e847b1a1e03d42d983930aca227a012c0251a2502b607782e30eae19d40f28c71167202b410781c501320204182825b026a26ac32282071a1605940da847b1a0e14740f140ef846a05fa012c799013202042618d0905c63e247c3822507720efc1dd81bf169a0cac68a80ef08fa11ec1ee85590306343c086826904ca07244d4829703ca1f142f783370d4e13cc0328d07004a185a077c4c31a2a3e247c3883d1086066c68483b90f320ef41958d15169a0eec1df81bf182e343c0e489a90f9a03bc06086f30d7e342c0da8d070d4e2bdc575818681df34541dd83bf037e0ee404c82e3052e0d743218337007e1aac279811f01de1c9c0958d06833703d468741618b6a0f6a0aac105003e0ca41b3858f02aa02d2025cd0f08f611f4156804b0d4a140c29f85af0b1e0c7403e84931a0e34440b083c8832b034c0dc41939a2615bc04c8541080e01cc02ac0550435062e2638d0701ca1caa0c4cb410b0a343a0c1c06b1a1d05fe11b8227005a05b664d8d0a82d70ae42ce41658b6616bc3238d210e52342a0b0c30106d50576689856f077a101a091cc9b07d6319a08ec4830aa902ae6358c63046e0d1464d80aa822b05a420b40a79f5e029a064c4570191040e6868729044e17e418f410184b21fbc105844881f7003400a85d881cb0c0420b40a181aa09341ec868c8117021404589f1046a015c05080d515b63322050c0e5011625fc11a805701421e5c3ca87910522341c09140a1811625fc04289f3046a015c05081c51a12080a050c2e5014203ec3b1858117be1f9a050cd070c51022e3f680a10116001c172823500ae18a420b8d07060205ac68740cf8602105a050c1c51a12080a045cd130c9e022c0eb856d0141022e689864f000e022c6858c9b08a502863928d0a811708d410c84b3096a190a042c007010a022c6888d0f133e344c6878aef12da31dc0fd40858116033c042808106320b9411a80d30b6634442b7879b08ba1fc40508417065e0f140ea81d702d209841858d0b05960a0c334856500ee342c0b481e900860604687899f180e057417d81cd11720acc15b81890305028602b80a10ab2022c6878c071a22267c040879b030208d417287f108ba026406780850632034c2d98549082e0cbc1e281690c360984685866902ba00043338c9b020204741778127025e08140c983588203184c19940a18116343c603809905ca02140698d11022a0f441e58465077a1502045c0cf1a120e84042cd110116021411a8101019e16cc0508261063e080c68440a19a2226d404380831a0e190458d81030cf5022e0038d11019e341c04580a104063422050c2350b66015c0e289b31992066a045cd071a22021432080cf000e0b9411a85b3011602840b08d110405058668481c5136603ec0b286ae8203001c68880cf046a16cc180854904063422052c00705ca08d468380cf0b6634444978605014a0c043718549082e342430d82a30bf9029602b8d11019e326c051864f1a2628d463b80a51a22193c6898a351a0e015c58d855a814b02944328688814b341c49786051636332420940858146344402b8d07019e029404280870c9e344c51a8122814b033c2d98d1100ae341c58d8007046a1b2468580a3014a219c4328c59080a1e8c36c40a58b6608d43648d0b1936193c6898a3518ee1a22051c00705ca08d46888d071636033c2d98735014a073c3648d0b193602e405181650c760fac08040a3819e16cc0038235014a34443648d0b1672326c0518c15103504061988101036d02e613083ce814b028c59c80cf000e0b9411a8d070b6634443208c25014a) (ReplayFast.packedGroup 6 0x5bc33b8d1502ae11942fd8bf7167202cc2e9849f01ee137401d826d088e04f414f80c50e1e05da01bc0470fa2086401c8169038a34240e787d101da343c01b8d12808f00e40ea81d71a1e12cc0be855305060a5c6898091045500e668782e5007e08d401c87d1098e011c2c5804900aa012c25a817d0506345414b8d1301460b6c027845d0fe209cc3b8405581b20702025c0571a1e1f4410c823f1a25012668780570fa20054008856d047e344a023c05705ca08d43e88cc9031500e63e884a9045a00e42918d12807300e4686403f83c2001a01cc75b007100ee0c085ec807334543e8800705ca00fc11a80391a0e034c023864f0096015408a803b1a1e2bbc68a8bf70be900ee24a850d0b0e343c5778a350bf625b40cb802917ee1844154810f0dfe07440a882ef089a00ec02c8127024a1efc334804880ab08d468481fe8097001c01c8d07015e021468a40479a2a343c4b680070bf631dc57780391a0e034c04082e5046a28d43e8832f028634243088c0705521bfc097812b008e08d401c8d070fa2050c6848d0f00ae2bbc332861f007e001c1e28d0b0546034c197826105ca18a40b48c77146a16b43608669017e193c18140479a22143416781d108ba053201fc0391a0e0c64003403980ae08fc68740379a2a28d4577849f013900d626983cf03aa0a5a00fcd15003e080c6844025804a03fc11b8301003e342401a8d111a1a157401b8184806b007c684802501fe00dc01a8d0b1a1a08dc2ae81d50b7a0b944328d15156e0c042ef80391a1e1264603841f12be1a34683808d0bb500e601280ff15a62b5c00f819d1a1100de23a8156806b009411b8301003e342401a8d0d05ca16f406d8039000200dc68680250b7a03fc5698ad7003e3424058819c806f028468840359a0e0f12012c0251a1600d2012c025193500d65698ad9008e00fc23a83b91a2a110c02580371a1e2b5c56c8ab7003e34241d9840f0ade00d2025c5410c1900fe68980371a1e2b5c56c8ab7003e342468a896d076600fc1ba8034808f00dc5698ad7156e007c68484651a1a067468781db06aa136a01ccd0d0b7a00e201fcad7156e007c0fd8d08807334341728128806b103c01a40378dbe056a01ac5b102fa0f3401c40338caa029a012cd0d00ae2b4c56c802d1a29007e0038d0d038a157400f8ad915a603bc68a401f9a1a001c0e2855d046208cc2e187ab1a16326c2de80e1107219b4130801f06561e645668a351496293468984750d220a1c2ed8d0f092e3444685819f0cc60cc424581b2803f001c0198799157e2b345688a351496293468681c50aba08c411985c30b7a03846898691091211d42ed8471050e02643d58d0b193620e4336826110e6007c20382e1004a11043ba82510a1d00ce6868007038a015c3d58d0b193616f40708839008a3452012cd0708ea06ec28380df007e0be404c87450e6500867048a4d149608f468a4019803200cc1db84b6803f341c6888641038a152417587b5046e342c33d8c9b0221001666480071a1e001407a8d14800b130c00f80051a2a02142d98d09038a004c07d40059a2a009401085bd000a007c68882111a1d009668380250f760012012cd0b098634240e281b48043007c2618d09038a009401b80211a22001401a855c806f034c41c40359a1207141718d07163603944d980bc804b001401285c51a29009651a80048043001451a80ef1a29007e002801f146a03bc68a401f803e015c2d984c31a120b8c0e280e50042001443b8d0e803f3454002801f0ed200860028a34803f001400f8c771a29007e00f80051a1e0384430401f99323e247c380051a1e2bbc64d8d0b044e02041a284c31a120b8c10f8225003e041401285a90b5e008468a833f065202d408e837d07c60f841f2804703020d8c1d48b410c4a0e02012cc9b1a16130c68481c505c60772010c005146a02043158d0f0986342432580250d8e06cc09e8d1503022d040104025893e3452010cd1512d606842944005800e34546898165004208dc1138d0b193608ec04c8025020a007c194840708ea343c23f87950102130c68482e31f123e1c41e88430c56192c0778b39149a292c1928c7118de00dc0b28021046e344c1138d0b193608ec04c8025020a007c01a8329080e2ce41928c6f18e2060c6878795046608c42618d091f123e1c41e88430c56192c02a84c31a12060c0e28b39020a007c1948d0b19360b8c10f8f891f0e08943258005043602540a4804b100a1b5a02ac1b31052041c00e893110161074688899f00f100de683892f028a07cc0048107029210ac69186c703660a6c13180cd161e286c0c0815f099e1444155818f10022e9201ac0211a2a2904077402182ca009468980990102130c68482e3043e3e247c3883d044a210c68a8021006e01941ba803508ea343c5208195015900d629b803500a901965208756806f062468a40358a6e01cc22140219a2a06242618d09038a344c68a8b3905c6087c7c48f87044a00dc2b98021045200d435285af00f617aa01ac03706ea0414689801f0652345459c80250132102423280351042205a01ac0251a260264082801f065210242328021006e15cc1ba84c31a120594414806f06a201c4687864b0c5606cc0e684c31a1220a410781c501020264171821f003e00d42618d09038a345459c82e31f12)))) (q (q (ReplayFast.packedGroup 6 0x15420085b51a1e09346888253003e001c00883011a1a0b9400b82d509e601a200fc20d012500760078d071a2a1b8c685808f1992326c01683eb134a343a00bc00f1a0e1b8c36f808f1a16326c11b8cc901090056006800f1a0e052c4d5801c8023343c11780071a1a003401a800f1a1e341c11f808f13521a9c57c8d1300863324351809905ca342c64d8d091a2a0434355804501de00440078d0700ae342a008c3eb00020a5c1ae8038801b01a40068d11003d00360038d0d001e341c685892f011e326c143801102d2073c0e28d091a1e04cc0068c170a1a00dc3ca803f07d6019c02e810908590036003800f1a0e343400881c51a1203841c3800d03aa073c0c28d0f0266009423c85df02d20a1c68984871a160b94497808f002e08dc432886707d6134c0138001028e25740d683a70552005402f842b0bc204dc33584c903520694085812d0a35005e0038d0d0022343c0e28d09050e344c0078d071a1624bc64d8d1518ee25b46038167005100460038d0d050e344c00b801118ee345200bc007046e1572008c08f1a16326c039400d9a1600340088017011e326c0228d14806f003c6838d0b193602341cc40299a1e344c577808f032e00a4603896d021e0c5c01b403f96723452007c007001e023c686803505ca00fc68980991992010c03180ef1a29010e0478d0b19360dd403a8d14807f342c03b8d14801f003c68580771a2900de56a801d98ee023c685807b013e021a00bc007046e00da007cd15000e01a46898d0d01a6003c00b801d05ca02641778d0f0446023c2de8cc91a162194433802715ba00fc02184db12be0e2a021cd0f17ee345201fc00700861be408b40179992023c6858c9b005a3452007c069011e342c64d800f199202740168d14801f003c6878cc91a2a00040478d0b193600b4433838a801f001c6898d0d01a60f9c00b8069003a186c01f805905a6003c11b81b1012a0abc0f6409d800e343406982e5046e13d420b409187d600b200bc00700d2344c00b823100b100766648d151a1e0074685808f193600b4433825f0121007600e822f1a110076003808f1a1a03bc68983e700d200d46858d1101a201e41ba80c1112e0d7400e408f9a1e38245268a4b011d02465a081f9183a14f2047c38b1a2900ae09982a300550236206832080a3018c028406587363442001c00300c9012600180488117000c08940878006048a042c0030ed5020e001814e8103000c079402d800600b2022c0030089012e001804a80fb000c3bb407b80060dba03cc0030f6101de00187ba80eb000c35f407380061862038cc6b0005014e04c8749072a008c3bd805280df1b3c06b83430bc6082c04d40339f5e03c4019406da18e344c05b84d480d7342c7e28742804307bc132802101dd01a668a806b1a1d019e3ca80c280a705e40f882f480333444029801901f9019619481b10a6e02aa02dc05b00a616540d6401b86ea030403481ac8033006c00c40398072100a02cc2e5011d005606c8015078d015e043808301d1004e00980fb1a1901560fb8d0c80971f841f6404999360582023c2951a0900fe2ec8d0c807700d4451400b8016039a01bcd0d0c36157201ac081000d002668a8d0f17ee072a001cd0f000601ac68a4003806a341c00481ef006e342c64d87d11a1a015c11a81cf000e1b6406a80dd01b20a0c01f879b030233240018a3500762c6c688851708be34545a684f718ee1f4c344869b0eca14e2001ccc91a1a00240f78007007e1e6c0c082350ade1f4436c81cf006a341c01b8d0b008e190c0868d090006156468789a901c6293462180f8800700240f780351a0e343411a80070fa200fc2b78d15039e00dc68580470c8604346848bf916720b9422e87f101321e6c05c8c9b02ba189c168832908ca311400184ed05361a5c45c8530808f002468680371a1600d43e881ef046a001c36c80d91a0e015c06a803f0ade0ef46648d15014a145c59c879b03020b9422e838502de0da468783531352310c353808b0d4622a42dc809700e900fe0048d0d00ae344c3e88235000e1b644308d0e807728d43e880091a1a08d4003805701aa00dc6858c9b19922d3456d8765068e31b201ac0090fa2001c32940099a2a34340038057006a342411a87d1007608d401a8d090fa2011c3e880351a120b8c0e282350c9e033c59c80371a161e5401f856f0ffe06043f88239193624bc004804901a6036414b808502de305c687846517422fdc2f68c4518e21b5c08388b102e101263e880351a1208d410340479a0e050a01dcd130a9221846874035806e00d46898d0d0c9e00ec683800701021e6c687840d1672060468582a31936301c0998027005606bc17b895f0bda13b46228b7d073100ee01a8d131a1a2ce401b8d0b0f2a001c040879b0302026411a82e519361f4406983e70f7e0454042849503860e141b4816f0ef2092c6878c45105e301c36b81070486088201acd0d167200dc685879500ae08d463b8a350546326c3e88d0f15de25b4603800705ca0c5c01a80371a1631dc59c8c9b10ce1d346644035804e07ac0d780c70002070c01a8d0704c214e462c810707dd00e603180ba806f343400380371a0e0f1201bc00705ca00fc11a8d0f0072071468480550c360f4c01b80d3060200ec02387d1043100ee6898a3501522bbc688858b06d2) (ReplayFast.packedGroup 5 0xf146838d0d044e0b940c680e1042a0a1c2698d091a22098406440118006001c686803505ca089c59c8433013209a41ba826b03022e1c3d78d0e8017001c001800d1a1a00d411382e51936345403483c51a0e004418080e10f06004c56d81a3092e2c7c58d8d11002e000c00a8c9b005a22244468d0704fe10c459c8079043a1c546388b63035614ac26586390015005e59c8432802b000c0038c9b044e0b9401a8281167210ca009cd15149a292c1c58d0e8023000c0038d1500d20f146838c9b1a1a00d404c822705ca134c130827704d20dd40088a4d00921b8c00980070006343417280351a2a01a41e28d07044e0264269827704d20dd40088a4d009218e43718a41051a1e641428181051e098464d871b07d22ce411d8d0f0f5e22340158bab175a132c68484ad0696046a009cd110a32223411d4011800e000c6868035044e0b9404c8d1500d2134c13b826906ea01e2007c0070006343411382e509c6139c16b400d9352343a005cc9b01210016001822700461dec030800700060b9401a8227067e0c5418380530aea0ad2001c0691a1e3454006800f1a0e00146648002800b08fc6894003800e005c0478d0b193600b44328867004e1c5c0058043000e004c0068d0d006a17ec172808f01de018c008800f1a0e005c2628b1b004211946858c9b005a219443380270a72344428b8497003e005426c84f317ee2d0444a84ed02c6001400183bb06ba0a5c02780510d01000e0038d0d05ca00d404780ef00c6005c38b8011012e000c00c80408027001c6868011001a003c683808f002e131458d80350bf60b94010818101de018c23280151a16326c016886510ce009c29c8af70e2e344458f8497039e004c16a80dd17ee2d0427681a702320014321835d00ca025c02d400b880201d2002c007001e3bb400f8ed901362d0400690f92272005400e8fc30d9e002c68680351f5e341c0378ff108a20a9c0478017098a2c6c318806d097e342c64d802d10ca219c01390910e5601fc3b790c7000a04346848f6120f20a24019815901162e2c5c0870504e1007600e8ed91992007e0068af9002e023c6858c9b005a119c01e83ea803b001c0068ff11a1a00d47d78fc3001e3bb4683806f08a2007c848801d0ece08fc863401d803a3d8c685800f0546341c206813e803f003400b800f1a0e023c58d8cc9098900760038ff1001e3bb46838d0d006a3ebc7e181e70201005e68a800f1a0e1b8c685808f1992326c01683eb1a1e097c003800d00220c0468682e5002e33240078d070dc61b7c6858d15009231dc68980350d962074047801d0a721a041ba8dc9026a00c40288069039e)) (q (ReplayFast.packedGroup 3 0x85c0358aef15f22fdc28490c70d56050412490910ece01b425f8001010605d403f914720f21dbc32a813b0101000600380031a220f146838d0d053e02240d6835d01d600041b4868d0f9622a4429884b001e00ba008c0070006343404480b7006a118c7d7800b1f8a0fec04c800d044e0b947f8826b04d2060489c837500d22ce403e83c521ae341c77686cf01ae1b0c22882a70022451c00990f90a72305c1008d091ec600ec0bd8131000a01ac28480152122005c21a869a802f224402690c7097e1d9c03f876f0102056435c884e802b001c00686a31a1a2c6c42085770e72011c45581ad00021f72009c003000e) (q (ReplayFast.packedGroup 2 0x16440348b3900260f1421980710096341c13a853909a6093406e8adb092e2c6c6888c17001e08046848d0f041e05ec00d83ab052e0da41d240018006001c5a08d0d001600d4008829f000a118c7d78fc507f6026400682271fe201a460b83c5002608046838eed21f214e46848f630d46032c0988d0f2272) (ReplayFast.packedGroup 1 0x33240008d13146a345463b8b41001100066878001149a3454525838a8003345400180071a1a022401a8099001a089c1728001068a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8088008000000040080000000000000000010008010000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8088008000000040080000000000000000010008010000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8088008000000040080000000000000000010008010000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 76, 87, 100, 175, 186, 219, 231, 235, 243] 0x8088008000000040080000000000000000010008010000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

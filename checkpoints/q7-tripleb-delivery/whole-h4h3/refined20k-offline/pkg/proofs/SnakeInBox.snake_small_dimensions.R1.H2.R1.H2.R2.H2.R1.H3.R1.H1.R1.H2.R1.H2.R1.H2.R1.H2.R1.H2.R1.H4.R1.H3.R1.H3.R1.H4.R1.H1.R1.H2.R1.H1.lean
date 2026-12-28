import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19226444809) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10216d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1c619c31823) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436869) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x154878)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023f4768bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1181dd)) (.fork (leaf 0x2022043f841) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde19c27847)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x152874)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x107131) (leaf 0x1ce39471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1722644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bf)) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235469895)) (.fork (leaf 0x1e61d439863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61b435863) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2dc53837) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x185703604)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4e01c)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 60 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee62a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c728e3)) (.fork (leaf 0x15623445883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b7)) (leaf 0x202304588a1)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x102169) (leaf 0x121812))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ee2dc59897) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15587a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x420740c815)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca31461845)) (.fork (leaf 0x10915f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153876)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (leaf 0xf21642a819) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1101c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a626c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61dc39863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x122894))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e23bc758cf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x188f0a2ac)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1ec3585b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10e1c5)) (.fork (leaf 0x1c61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x6604c)) (.fork (leaf 0x1622bc54831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b42682d) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x151872)) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846e8d1)) (.fork (leaf 0x11e23445883) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10c16d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe61ac31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c72869)) (.fork (leaf 0x117197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ee37c6b857)) (.fork (leaf 0x105175) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x102139) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1816fb2a8)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1141d9)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a6ed2a4)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642a819) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde19c31847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xf61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d61b43584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1568fc)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d62bc5588b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1b23542c855)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e72a2)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0x101163) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bb)) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12e25449883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc5588f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a17b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x184f022aa)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234466891)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11519b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x117195) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d452825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17def42a6)) (leaf 0x1161bd)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043f879) (leaf 0x105603262))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xba15426845)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1578fe)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469853)) (.fork (leaf 0x1021c437851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1181c5)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x173ee02a0)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10a16d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c63857)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18ff1862e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a23344684d)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x106605262))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1528f4)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c23827) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239454869)) (.fork (leaf 0x1b22644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x63e)) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3a473867)) (.fork (leaf 0x13625c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3946686d)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(finish h)⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15687c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10416f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee15c1b817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc56831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x176ee65ca)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2b9)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c69893)) (.fork (leaf 0xf61d439863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0x121892))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x10617b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 56 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1558fa)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x85)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220430841) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1538f6)) (leaf 0x10e1bd)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61dc39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f87d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15787e)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1c5)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1722d44c839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1518f2)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b21842c857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x13623445883) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61cc35863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be35c4b857)) (.fork (leaf 0x108175) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b5)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10813f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181d9)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043c861) (leaf 0x107607262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xda1ac2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc35867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10d1c7)) (.fork (leaf 0xde19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1131e9)) (.fork (leaf 0x1b22844c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x16a2cc51833) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16626c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c62ac51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3783f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc1d833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1887092ac)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c16f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x114a27)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1776e75cc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x104131) (leaf 0x1ce394718a3)) (.fork (leaf 0x15626c45883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c69873)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1422644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2bd)) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13625449883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c69893)) (.fork (leaf 0xea1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3184b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1857032aa)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac71863)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354648c5)) (.fork (leaf 0x10218428821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x87)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b839) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e6f52a6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043f861) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18bf102ae)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19e324638c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2654170449d96f2126c24e851f862e0b0a287cb770b2e024411245058dfa28a436c45038cce124c5bd44f18b2e16643ec448788e62dfc2438b7d16661322272c66916e203fc271c135026e0b62269cb37164e15d2267c59b0ad913264378a811489131e2b6849f87460e8416142b796f6257c15b8962893b2de45b8849b088a0b0c166834289372dc4222807d01ed124e5b88445010203da248c399072e0b0a1c0c92f07010dde1b8837705b11236821905286cb0d9473d448b86ca39e2244c3651ced12061b28e7488df0d9473941198232363a236c1191b19115e08c8d8a889f04646c444338232361a197c32f1b0110c61978d7e88470cbc6be441d865e35ea20ac32f1af10cc61988d6287d30cc46b043e58662357a1f1c3311ab90f861988d5a87bf0d8468043dd86c233fa1edc36119f90f661b08cfa87af0cdc66f433f867e333a1eac33f19990d561aa8cc086c70d5465f433399620d8c1998ca2878b0d8c64f42d796d20b5a0c2cb6d0309059e5b48166813b2db404e408396d2020a02bcb6d00ad0ee643a8b7c8767270c62289c687572dcc04b845f02510e7e4a2838193d627021bfc76b18161da21bdc39f05850db617b8663127619721b5c12d16e50da674788931d210d9673780011ce10d5e5bb829b0e021f5219dcb73025200a4097433980fa01e219aca2b145a0b12198cd5705f23562197cd751aee060e381870516ee060c5bf43099aca2f046b343079b2206c46c941199b060bf46c2400b801634f4696400b86ca04641b08d0306b233d41ab8ce5067e3354197830906620cd419c8307001641448278c648017002c6394307860e320219cc33919150cd619a8c9886630cc46544309861232e2197c33b198d04661b08359066e0cfc1aa8d171a3234146838d0119e233cc6738ce1199e330408c8333065e32846518c9d1922067c6474119996232ac08c8b7286cb346c694436386c632341738c8e86c70cbc648436199ee0bec67c4359866e0d5c671433786b20d8419b8333065e32cc65a8cad1942328c64e8c91033a323a1b0c35519850d6619f8cd086af0d5c1aa833b19890d5e19f8cd286ab32ec0018cbc867f332417b8cca86770c2419b8cb686130cc41848ca686630cd41988c96866b0ce419a8c8886730ce419d904f209a318a19dc00b18e10ce61838c7e866f0c241998ca486130cc41848c9486630cd41988c86866b0cd419b904d2096318219bc00b18dd0cd61838c7c86670c241978c9286130cc41848c8486630cc4199904b2092317a199c00b18d90cc61838c7a865f0c24641832f0662411c8228c5a8663002c634432f860e31da184c309065e41248238c5c865f002c635430998f20c1e5b68c7480172da463340098012301400543058012300c005430380123004005430180122ffc00542ff80122fdc005400780122f6c0054005800a2e7400342fd800a2e6c00342fb800a2e640034003800a2e5c003400180022e5400142f980022e4c00142f780022e4400142e780022e3c00142e196de2dac5c442d996da2da45c342c596d62dbc5c242c396d22db45c142c196b6002a15fcaf900150af64558006857722a400342b9914e001a15bc8a5000d0ace45180068563228400342af913a001a153c89b000d0a9642c8002852f2154001429390a2000a148c84f00050a16426800285071c5c00342618e2a001a12fc713000d0956388800684a71c34003424d8e16001a124c709000d08fe3838006846f1b54001422f8d26001a108c691000d082e3468006840b1a2c00341eb8d0e001a0f4c65b0005079e32c800283cb195c00141e18ca6000a0eec64f0005076632580068393191400341c78c7e001a0e2c63d000d06f63078002836f182c001419f8c0e000a0cec6050005066e00386030009066600386010009065e00385ff0009065600385fd0009064e00385fb0009064600385f90009063e00185f70001063600185f50001062e00185f3000105b600185f10001057e00185ef0001057600185ed0001056e00485e70015056600485e30015055e00485e10015055600485df0015054e00485dd0015054600485db0015053e2eb8008829b1754004414b8ba600220a4c5cf0011051e2d48008828b169c00441278a8a0022092c5430011048629f8008823f14f400441178a72002208ac46d00110446184800482170c1c0024105860a0012079c303000903b6180800481d70bfc00240e985fa0012073c2fb0009039617c800481c70bdc00240e18586000206bc2c10001031e15f8000816f0aec00040b5856e0002059c2b1001102c61578008815f067400240ad83360012055c197000902a60c98004814f064400240a5831e0012050c15f0001027e0ae80008137056c000408982ae0002042c155000101ee05b800480ef02d4002407581660012039c0b1000901c6057800480db02b4002406b81560012034c0a90009019e053800480cb0294002406380ea0002030c0730001017e036800480bb01ac002405980d20012021c065000900ae031800480530184002402780be0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2dca1aac3db1a561c4c5b88d1b1a3e0d5468280c31a0d1d3e14782708e970c8c19482c287af2dfc2cf8b7f03020f5a3a4c9c11882271a3a3cdc30ee637122d4c5a916f91d0600485bb0bb104be0978b728c230b9c45986330c211c6e5718717956a310c55646bd8d7a32ba1edc3db1a691ac635890168e2b1ac480a471387b634da352c6a519b51a6e34d8cea8e232de401d805f06890c7618c831d15d22ab2387cb77012e0a74112470d96f621c44ee895e8e172dd43338b750fca1ee2290c5210a1a2e2a1bccee306f23b92384ce170fd23862383cf35132e3cda382ce170fde3862381cb79068603ac1a246f78efe0824170800505b11bbe72a829b1ca51b9e7128e271c2e38647058bd91c051b8677189151dc91b7e3e98b76868f0d1c5bc40f596e203dc5da80f48a2f2bc428b8b7e8dbb0bcc25946db830212c236bcb7906962e841a346d593ca2702369c437089616341d946d181b2170413846cf95d219ac55646cd9326263c5c6453d8a7a2e02334c6690d972dc407f8ba101f51b262cf82248d8f14740d284ea8d8b1c9439582c485370a6c5b946c384ee099a360c27704ce1afe110821f058519e63808760895b1ce439d82c487bb12b45bf43d78a4a19e21b0c2e70c210d6639a872f05890cde5bc88b1158623ca198cb750f7a306c3dc432f96ea2c9437187b4861324ec49b82c482672dcc1b58baf026504665618a190cfd040e1fe83f91715037e4e28c491381002e18486bf02320cbc19f8d7306620f741eb800b066e0d641b08d531aaa346c0818d051a82335c06f8b708207337c67986c11a0a3504673810316e51b066808cef19fe34546928d2d1a710f5e1eb8d0f1a36348a1eecd1b07ba349469d800b1aa91afe1838d9c861336bc6d686bf0612367a35fc33f1ade10c423683e9860e366a19fc3e90d7e0f6c69d833f07ba349a35fcd5107b634d469643db867e346c69143558666342a19fc33307ae3442199c3db0d7e1b0419f83550d7a0cca360c6a519b91afe34d8cec8d7b32ac31b8cac8d7739840038e628d733a740028e9e8d6f3aac4678eac8d6b2dcc7b884631edd1ace3598b7d1fd62b4c7f446b396f23fa427e8fea8d632df4809866f20211abe819830520690f7e81d800920790f761eb8d1507be1a6c1ac8cf087af0f7435786a507ad1abe34d8cee8d4b335c5ba8cd901022dc21b4ce9106d22dfc17a8e8e844b08945bb46a38b1a0b1445f89c08d432dd459286eb0f691a7e5bb870110561f6a34ecb810bbe1634588469b99ce026467446979dba3bc47798ee31dca3b5c5f58ece8d2b0b8417d82d88d272e04592878916311a461768323058d0a9e5be82b1054e290233dc67b160215da347c7e50fc61502346c7bb16e91a2e5628ab28d1322c45618ab2870f0e1c48a8b788d0f3f1c25d8fc88d0b1d9412481d905c11a0e4ae8b7a8d031ecc5ba42498ec209243b2439b87120e0c16c437b87360dea33fcaaf184e2ada33dc66f16f9039e1f580e707e119e617984a88ceb06bc27a81ce8ce7285450b82c48cdf2cd45ba466d90262dc401e80f882ff05fc112466b9182231c1624665818a03241614661890a120c161465b89de13cc5c546599646194a32bcb7b12c630dc4b2465586ee0d12329c95f16f519465218b7c8c9f2bbc3b0464d9f8e2a147e4464b933a26841704649955a28645be4647933a266c4d082e10ef62e32322cac3116e2aba321c29503421542320c4b3178612b231fcb7702f208e4113463d93ca27c45c6463b85d6102c1f64639929e1a9c4e0458d929e1632017c02f16e118d645a82c48c5f25343174631a032168c80d462f916a270a315d0190b42406a314c70116fd188e5118a210589159e37d85668c4337246ef413182622dca30fc96716f5178659e85e08c3b29cc61d8a768c37174c47646198e461b8436c43019ff60c047fe461397a6099a307c88f14dd183679a84011e6d182e170886b12cd182641d836a8b9f173c5bb412d96e62eb409645cf96fe1c042e7409981322dca303cf071e3918167be82ff1efd180e5748ab88bf740742fd460188e615b22ffcbef0ae917f63ee8b768bd717ac81345fb8bd640922fcca7f14fa2e322b2c71b0dfa15922fbc8b911d517d653a8b7e84472ddc1118b750fc61f722f9c87316f917c63948ab48bcb17945bb45ef8f1a1b622f1cb530bc517b64848c0b120d17ae8108303204517a63808a6e8bcf151458845e59692178e38087d28bc32d145c645df8f461e8416245dd842e09922edc7211571175e5bb87dd18621f522eac76118461d8a2e9c90f12222e322e7cb7716fe2d2457787d30f461e842a282c5111629ba2dcc89316fd16b644488fe8b57240461f88fe8b5321c45918a428a4f149c5bd45a790ca23aa2ccc4af17c612c22c7c94513d6272a2c6c94d058915fe45c8ab08ae70c4c18682c2810302043348b7a8a3f0c7c28f45678a2a145c3b0456585f21e5436f86d88ac30604254455f97021e542adcb271625156617c86df0e4a1b622aac2f9042e088c5bb86ff0db115461378bd704d115361ff83fb05b1152e5908ad516c9152640a88171719151e58c8b808a8b289c51482c48a872e043ca8c2d058a289c58d454192262434170453f91922b8447f453d8b2e15b229dc9e313da2e32291c9910a4514e61d383a90585149e15b89630a47) (ReplayFast.packedGroup 6 0x108e1ec884d1dd50f661b4884b1da90da61b483d9084611bc742436986d23b021ecc5ef07b2212472445ef8b92211c71945c98b8e211470f45c78b4a210c70445a58b4a21046f945a5886620fc6f04433882a10cc6e54415860e10546db433985ee004c2488338860f0f841838da4805b003c00682e7009e15cc016407985ee031403e821500f1119e07c846687130e2448d892507061a522c2c77904021bda29ac72d141e0be437e86e30bdd11ae17c8a1d0f4a1862156c9ff0d590aae15682aa82e30ab40b8446988d611a216ec46b05b9028e23580a2810f11ac043405b88d6016a16dc53505b514ce2d285848a03172429942a38b920a8a107c5c9041d06262e48188878b171c28042458b8e09120b4c5c702d10cce1998d31078a1acc6a443e186660f843578d3286030c043584877860221da439c87310ed236e7e28fd891b33f0c7ec48d79f8a3f5a469cfc31fad23467cc8fae91933e647d648c79eb61a6a45ecf331e9122ae7988f4891533ccc7a348a79e623d1a452cf071e3d228e7848f1c91433b7c77a489f9dc23bd244ecee11ded226e2408eca86cb38f41b248999c7e0d9244bce151c5122567098e2891273854715487f9bce37f243ecde91bfd002e0058dd690f7002c6ea433390f60ccc686487b9a1234821efd02b07bd11b681483de886340ac81743e9a05240ba19fc33f1b7d0f5619f8dbc80170cfc0058dc086ab0f546d3433f90f60fa4236843106aa0cfc6b8487b87aa36aa43cc3d51b510f7e81683de8bd7407c2f546b1a01e1ac243bd00d0d611c56805871490eb402438a43019fce0c02439cfe506011af67f186bc90d73f8435e46a59fbe1a92434cfdd0d4921767cf86b590b63e3a34dcf6d0d35122e7b5848a8c0b3da430286b51eed18163028f8490b7216442d8f630d6a3dca42dc6051f0121667a688579e72215679188539e1e214677e884f9dce2136768884b86d23af2240ce8d0901115e7458456889f3a2422746b99d0e113a35bce8308450da623786b70d723a041b48e928d731ae475046b78d6e3aba1b2ce5106c91076727841c87c739341f146ef9c960f8a35dce4707b111be424846f0d7639143778e568d771aec73248499c5e211e70d88459c0a210e6f788419bba20fe6e384339b6610561838da087c3351c1e243078d660c1c21984151ad235141f04307860e3652359cd2f0d5f342468e4363993a0d8a246cc9b06c50f7e24683df0d5e40e21efc3df2081123624686b30d5e40da359c3df207d0c061808ff90d663fc2180c30120051af635e8ff70d663fba35ec30120011a963528ff50d663fb2352c3011ffd1a6e34d86b51ef51a6e3028f888917122c35a8f78891718147c3448989121ad47ba44898c0a3e0a240c48109120da474d44898d723aa2240c6b71d6d115e22b848106d23a62240c6b91d4d115e35b8eb4889f113c22b83691d2d115e35c8ea4889f1adc75944238846113c1b48e94889f1ae475144238d6e3ac21b2c36508461bbc72f44238d7639b220ec48b083a1bbc72e441d8d7639aa1f1c48907c61bbc72d43e38d7639a21ecc48107b21bbc72c43d98d76399a1eac3d508ae0d546b6842287ab0c1c6cc43c5878a113c20e83e31ad50f161838d9686c70f6434d86a507aa0d8c1e286bc8ddb1bb45ba447988f22dfc5088b7c88c7287437187950db10d067b08f5f06823d7c2238f608683275c5bd40f988c62dca07bcb7916e200f407c80f706822ea41cd4647933e191a263cb810b2a131a41ecb810b36131a41dc001117e222c42e4837835e1b0a36ecb7f0b2a1b72348c0010d2120d617b80bb012201e2327c04d0c6e193a418c2f700fa0e4403c4051809a014457487608447085c1114357851e0d5a150c29b05410e965c083a5099d20b65c08b2514362c4a282c2f90a0920a61f88be307e50db6353878f06d90196039806507dd1ef6033807707dd1eee1fa8baf07dd15de5ba87bd181a1eea2b8cb810aee2f5c2b8412d825a04c22b2ca290ac902e617d80b88aeb15d45c0456d8ada2e02413c577170112a62548b7e8fb71f6c5bb47d78fae2dda3dcc7b916e91ede3db8b7490471ef45ba47d98fb22dda3eac7d516ed001e003884a87930f245bd481b800221723feca4516f91fde5388b7e8fe329e45bf47ef94de2dfa3f6ca7716fd174618285d081f703ec5b8469985f61a623f5c96516f51f764b08b7a830b060c0c2409d81320272163c001058d1f4e4b18b7a8f9f23cc5bc447191e22de20b0c2f902c10f2e1e58b7a879b0f345bd43d187a22dea17fc2ff08e10f3e1e78b7a8e330bf438c47cd85ee01e207fc0ff16e11f2607b8b708f8f03e45b840fd81fa2dc21a1c34316f11ece173802c8f630d045bc430b800a0c2a3d7c4ab16fd12ce2598b7e896312c45bf44af895e2dfa037c00300dd1b6617c86d8845308a45bb422b84562dda113c22716ed0ad600382b4845b08b45bb434b86962de21a4c34916f10d161a28b788f5b291c5be47a794922df23d1ca4b16f91e864758b788f370c145b2479796322e02004c00916cd1dee5888b808ee71ed45ba476d94822df2389cb1b1701197658b8b808bb32c4c5c0412b82562dca094c12916e515be2b78b80897b0bdc32e44b7801217621f2c4b7097a2e2a1edc2f90f2e085c36c86fb16ed0d561f283551a96350c6a08b71027a))) (q (q (ReplayFast.packedGroup 6 0x144c2544afd8dea1de43b443af835a2b5a1d6cb7b0cce26843414045875e0eb43e4402f808a00bc3d94a9395262a44170443f887e11245c549e9817e27a24dec91313791ef648282490a81019603287bd01fd2bee5a48a1f1639258e4b18b7c8a5314a428a8ab687f70bac1fd87ba90bf217c440881a95f3350c09e8d4085630ac43f643db858a1b8c1ac8b75058a19cc1ed4af7886e10ba578c8650ca1033e06780cd1385156616286230dfe15624d2c9a516ed2bae0278ad695cb284c58e4adf87860efc07d4add95d223fa56bc0310f652b565be8b7905c224b443682bd0f9d2b4e5c08b4b0cb92b3e28a84ea92532dd43f1892895932dd43f186e90d192afe56485da954b224453d4aa195a62df254cc2ef058d0b3e5be82cf059a194454bcac316f12a5601a87b285630ac43f74a8784ee06bc1344a7f895212c417580ad05b129f63b786f506fd29e678189f99e363cb44fc4a7796f21504170886d0f9d1dae130876a8c57406c3158b4916fd28061468a0094eb0c6c18a8a4690c3218440d4a739f763f3a538cb750fca199c3dc4a6f96ea20543f0857694db3ca479f47b996ea1edc60b87b88667346c199448d80fe23ba1b1c48d007e0d8a535cec31dad299e7e38a931f9107ee6e181fb1b89104679a84111e6d299648989be94c33e947dd4a5f87d211b20e2c6790e02071252ecded1be9097e5bb86f50ed2097c2fe4a5b96ee1bd43ed825f0ed1296622c8a578262039c2714a53826e2dca0f5c1eb0bf91fce70b87f31c31192e79a864b1e6d07ae10581eb0fa5294630f822f0ca5292e17884a890c7218c40d4a49864e0c841614a47842608541614a45850e09a2521c08b0171240e4818c391209290613b81a104d128ee6e187791b8928d673e85f31cfd16a67af88e51ec109ee5be8a1315861ba42d4427584f609d45c54a3389c61f1a518c70115c619e40e2c1c50ed127e645e885b118e3d5c464848b13f11f9e3f087e6866f2de44388336945f198c1624a298b2a2d545bf4a2581021f2250cc6d90589284612a868c940f2dcc14a81288fcf1f9c5c64a059e5a3d0a342c1950322071c3424a039cfa0b4c73f4a0183760992065c0530195177614785dc93ff15041708883910624224fec6c5155d27ee571867893f3234c7cb89f31f5227d67df8fd293e721cc43585eb10ea0fa42fd846c93df2b9c00449e984ee190a4f3c21716ee267c609822293c322244328a151035277e3f282e093b70a3c5b949c9864e0c8435f49c79bea382a4dfc9b7187226f63168ae9120926de3168ae9120526ce33184bc93532de42a082e110da0cda4d3c66712d126963f286770fb1268e32882550f4518561328bc904d50d8630a8360933f2ddc37a87e30fb5094e14182530fb5266e5bc8ac30c1721c40e4c7a103921f3a293cb7b0a4e148c333860a93072df45618a091305088e10b822316ed265e5bd88711666194a284c50909d5264639b86c284471bd4111498d96ee167c0c0870e93172dcc06c828f025126165bd86670a9508463b982110d19260e5be891d12591c365bd8b330e1925ce2b6859b16ed0ee6407872310150b4e1dc82d316f5259e56c8abb156d25965bc84f5007a0d0a4b1c6e915261db24b0c5950b421dea4afcae50011175e25483eb030602642eb495d81262dca4adc80f0e3b1c7440549538e0623bc0e7494b95de19e2398c7310e5a0b124a4c1ab05851c9e22c80c1085d187630e8b7e855f23fc48182af0d091c8e3938723058911fe5178b8108fe28945bf49418e662ba45564229811e08a249fcb7b0cc62ccc2a5cb7b10e2152a496cb7d0f461e9c43686e905c10ae63d382b90ca124ae347854112531ba43db4927941a283c162492390ca206a394c80f0e52202a490c5fd18421f62487ca0d121d24765408a8305c111e623c847316fa246659285d8922f1ca45628ab8921f219c41d490d859a0b1a065c0310196068c3d9490185e20b1a47dc21d04360b0a479c1f303ee1532478c47d08f60b0a0e5c1cb178e0732477c1f303ee0b62476c0d908b210ba475c28d04ee068413846418c822dfa337c66f16f923a601d81f703a1239e5c08b23142617620dfc033037e1eca472c44b13ba2dea471c32b065a0b0a470ca1b143a0b1246ec8891035111e46e89d7088e2dea46ec9db16f121764eb89d316f22dc427a803d0689216e7a18f450c1a3ca47858f148a972dec4e98652860b276418288170a95113e5b880ff17561f1a1f1c6f7112a388c42183651c6a0f8c35b889b1c1e113c76288451142389435d8eef1092181c71c8f031e2e107422b8ec71db63bc47828f1911523cbc4638f4311923d5c469848b10e63e5c2f58fa908623efc1ef8fd30bf621ac43a485980fe03ea42bcfcb0d4921567d08fbc90a73e847db44899f223d9424448519e763d3a427c46f1e5521367888f2a90973c4479248499dd23bfa423c3691da5211675f8ed28d773afc76c444f8d76113a35bc6bb0d6d210e70e8e309083387471b483f8b4a381a37bcdf11c0d1ad66f88e0c886710cc6ef4307860e36ea359cda31b751ac61838db48d5f368c6da46ad8d5a3f3442e8fb48d5b1ab442e8fb88d5b1abc356885b1f251abe35a8fa28d5b1ab424488591ecd1ab634a88571ea11a5630c88551e79186623788531e4d11be23788511e2511be211884f1e01) (ReplayFast.packedGroup 6 0x1af47e78fd10c9a3ecc4294c8b9e7e2d965cd8f530c092a2e5458fc891b72df47cd8fa51f82236c43985eb162e17ec43a8b6510d52cb6596879a99133b8c1c38ee4990f19cc642c86710350e167728ee3070a320e3708b7897d73b8c5f58ee490a321442444c81927a0e3c5bd4c7f919612b231ac8bb0c6915d65c0856f17e215d263ec6a90d4e188a441c9eb110514fe448853e98f71f6460e87d694471cbc5718a23156931e663382c51196270263bcb73051e04ba63ac1a9035a0b0a07dc0fb16e131ce5718c7186b22ab2614c6eb158a1942340cc290d0131be79a8411020b041416c4c6d96ee38043848e0b1c410f865b88d1b07c131ae5be8b250f45290e19a88cb103512c62718a4281d312a407484b098d32dd43f187b88bc7178c5bb4c679286251c16247f5928e19f425e47059c2e386438287f5171931961cb82cd061a2a62631c1c3001a0c7c0198c5698c300cc1a143e5827204ec1f284e28dcf389c3738e011c1518be4e9893916b618bc1624c5f84da2edc1324b5992722d6262ec4751201316e166834c98af0b0c33287b28e3f13045c546118e3e1842625cb770b3e05fa5eec0d10f99179e3c485e68c5718ac3188b768ff3385c3fc8e18868b09dc0e7420796f20d1c5ee83448407080c1038b8a8f9b024c3e64c49817602f4161471188822e2a381c7030e220b62623cf571f7e122c622cb991f51310e17987ba9027203c40981ab186d2b364088acd0f3531065ee83cc987f2dfc28a84a8987b2dfc28a84b08987130c5428b7e976b1aa435382c4825704a45da812a8ddb2df4376876c98771e7c5efcb4b16392eae07e87ba911b22fc40d8889111a1eea2f9c3f117be0fba169c2d30be62de21becb7b07a22eac1e540eb81d60df416c4c3981ca1eea60ccc1916f902060408b70986f13d460f4c339526000c16c4c198ffa30643d14c278f3e2d2458e4c238006102c16c4c1f807a073232acb790622195260bc4e3026530560be84a898232dec4338b230c3d303e447881a8d472c9458e46398c721a8a605ca1b180d0dae024836a98132de42228964980f22d44914c0595c62afe45c8abe95e32df416288e115e1300e45a881a8d431a845ba4c0194162d1c58e4a5394a62dc20b2cb7502ca1dcc5928b7c97ff2f9c0e84bf7901e204c0e746a18f221a825f7c175035605825f3c6ed16f92f8e354858c97932f2419d8be181ce0b62061c0c316e52f6e7678eed1dde1b8475d884497ab165c2d1879697972de401e84f906850aee3e781c905751e2e5bc887115861f3c4cd82bb85760b8210cc78b04322dda5e4cb73026a0234097406d8f9201b43e34bc78b86033454344cf9702085c2674bc58716033422a8af69787370c6e2820104120b625e0c1cd0152073a5dfc10f020e20a25dec1830e020f725ddc13902762e2a5d8c38d05e224325d7c11105b120c604a8830975b06b40e645e797022d242f3444b886e111422589cb115e2de21f0c33307c22be469549f396f21ec45f383488837111c07c841b13951ac617e82e088672df451a8fc111b62d944f94363963236c45b883631a361ac43108b07086529e651a834116363bcc7828eed14f127e651a8341163627e25d4ca3513e5231e1a088c689132c6c1a0848890af28d442b4869946a21a2302c3410c0921e658c88788d6f16a435b4369963216a450183691db11ae62d486b88b932c6450185c91c6d115e2d48456913716a444d43d596320f521aacb1906a90c1e5018b19060d0cfe58c833e88df280c2d48b1908de3c921eccb190b52280c1ec484794062c642d48846907f2c64501883e8b8f2c6450185c68c33280c2d48b190c31108e5018b190b52108c77f4ba794062c6435845ef9632280c2f74ba194062c642e48e30973b2c645018432882b2c64501841487c32c6450183e086672c64501833287c72c6c2d48a3506820f8a2d2cb1914061694706487f801621fa43ec00b10f9213e58c85a91406213a439ca3510e50c0651a830090ef28d443b46bd946a1af2435ca3510d5234658d88d091932c6c464448b8682122a34dc3411eba1a6a5cdcb1b1f292e6658d8f9683730b0c1bd82f107d506d60da81b905852e5e1368bbd04dd2e560e081c305852e4e39b86ce97231b9c6f58df48ff72aec5608b8c8ff31fec3fc82e0971f2dfc170891d110a17d22dccb5f05fe2e2a17ac277035e073207ec2f50b7103ee07e8b9f01f5218e445886297131f7461987d2881b3b8c1c48ee4880b10142068b8a970f2b8c5bf408181022dd25c2c31506360b0a5c1cb810f3e2d2c3bd4b6f92c2167c3cf8b7696db06a43614b6b83762d9e146826c96cb3f4c7ea864d1f663eea5b1cfc715263f22135c28f017e09aa5b0c277035e09ba5afc37306ea2e2a5aec9eb13992d6e45d8b5993a6270a5abc7890f222ddc10c828d04dd2d0e1bc8ed71d723b0a59cc5eb10ea17ec58b4b378faa30a436f4b35915a22cc162478b8f162dd2595ca85098a2dfa594cac3156d2c864078b7490f7219c328400b963221ec00581fb1b61002e1ea800a96373e2c23f8f8c963335945be86ed1acd28d65748ff294070d8c5b845a9940628d45bc434196e20d042d48b78962f40c41ef4b15817e0a545204b13817e06b45754b11835e2c3e28984ea96132dc4064827700621f22583c7471b3d2c165bf82f315ff)) (q (ReplayFast.packedGroup 6 0x28ac0008b7b19aa30b469c88d1147e2df269ccb79086a2dcc22c80d916ee0a3c04b82651a7e262c1a180a5004a291a66acb79086a0e2c5b9845901b22534515816d031a2dfc69e8cd516ee168c147809704ca262c19d83f10686153401285e701492f8603a8be094872dcc4a68a2b02da0634521883b01fa22245bf8b75185a34e44168b7c9a7303643c48b77051e025c69c81b09a7728ac69d867e87930f2403983d089172e642458b190b52280c34a8f548d732e6435c46b797321ada20ecb99083922665cc889886cb2e641b243d997320f62423cb99108d108e5cc842287c72e641f14d3f96e611641c5809710520cec2a64d3d96fe2d246674d3b95862df269acb7716961e243bd4a3396e22f045194c2d92c230b469a4d39884a10a41f54d3796f60b642a682d1079d34d62d085950e2534ce625821316ed1ac635882d884cb10ac53a826495432a8427e8b78897b020425e879916e9062e0c58a2d18e10b8e17182c69a632ba41ac8ab89a5f2b8455b4d2b87e20fbc07c80fd121112361e883cd05a21232694cb7f05e61b7405384a8841300dc10483448ba315f42e84d2796e200dc2274d258df6118a638cae918e10e4e1c9893d16f52f7e4a28bde80d70fd403583ea9a4716542d087969a4310d41c5842e8ab72e0449c855a9a3f00f417a4d1d942e328a68ccf151e5e22f446388d310e617ac58b85fb10ea21ac7e98fbf188a32b47a1885b0e0e3c8252ece250dce1c2452e4bb796ea1a3c2bb4b2b964a2dd2261c4c316560b625b5c447087211144e1893916f52cc63168b3094032dac5db8a0094b72ddc12f8c1314b5345e77189251dc934567118deb0ded31467cd8fa498672cac6194957918a18cc47f495592ae255432844f789ee2a845bc47f796fe1fbc62887f69a27274c45789ca8ee318b43b887649a23111c4e989649867130c61940a596ee0a3c11580a50449343e5bf8aff0a2603c605384b281df03bc07883429a1b02fc5b94d0b851e089257fcaff16fd34265bf8181187d340e06189729a032af456d8ab899ff1e543cc82c494e73e9453949bf901a208440546e58dca1f8c3b787188d0b1a144df4711889a1c4267ec6a7095933ee3c48afa8b1f230c2c74cf995ea133455a4cf791860e0267acb81199a1dea664cb8114263322679c1ad00592e6672182811c810cfe5cc833f17a236e219fc33f1ba12f466e18dc517a236c2678cefb1df20e4c49e8b7a99df2dd4592877299db2df43758871046f1db4628865083cb079411b82c499d7284c5be42e585ca0b1a2b0cb7f0b2e1582674c8b914122b8c5618ab899cf06cc4564ce596e2111401e80f499c7312419c4c3596fa1ff461a87a683f307e40fa8b8a99c303645b94c25956e30945564cdf9b9a1d1c66ecd9f0d6637346e781fb1b621aba66dc0cd04ee184e30982688fa72dec4eb87d299b320e44f88b4f0011335e5a48789164a2b92277c4ef0a11179e000818d0d7e291c5c085e716ed33562a1877a99a73cfc7a087071e42212a668cae90bb5175657185d4999f2dfc3808ae30fdd33361c9893916f5332e7e786bc999324e44fe4bd99dda0de45ed4bb995c6176a136c267177209b24fecb2311a1225e56289fc9127225c4498e171c32383c7018bd91c01331e2df86610ad933165be8b250ca132ae4e98939139924ae10b826a91a32e042ec8c310e2523264958b748d371a6c46846ef8d36232235cc6ef0d710f561ea8dd097330cfc6e948d197322342652cb991f5512062458f3b1ea9115e22b85a909023b325cdc4571d91181622b8ec6891718145cd40dd9eb2122a06dc0db01b90a061408b7094ff29fc5bf419383263292654c6731955328600a8ca8990f06346434c9d82da05744668c728963008425849e78432279a5f7c18d19412bae4998c9c93c3219c5be499182c62fba08dc11b004a043422748ad817a2baa431c8ad10c522de45b89e092e71ccc4c847938f222e043c9878312e506fe18f81be8db72dfc2cb86da899313245be4339801a0ce22c0c66f0b01160e33785828ab3063c2ac4c95809a3252632c47b18c92ec618b84751761330e48d839b124a1ac2605c94d1815184630b86108e3f3f1c7e486870e3d2e265c48b7a875f03241d74b698f0e197c33884bc89572dfc072810b0955243e49b890e836308640d8880504c90b5e16982d685ab0b4c5b482d48107020404146b390f21aca42cc85916e11fd63c387f499830a6c1478b37966e2dda65fc8cd11960b121edc3db16e932f6593865c99772d2c32e4cb9823e2e2a65bc47508ee0b0a65ac7910bb115be5c086610add32ce4388b3312d132c62398b7e995f21c45bc4cad9eae122a2afcb81145a157a652cca516f9014e02987b299570b141ac86fb0f0a328a654c8f115312b4e5c08933164e1e245694ca78df6328a06ec0dd0585329648e86e90ff9328e37186d8994305b4498888f190d2cc63b887668f372cc43cd4c9f853628c264ecb2719371e245ef468196ea1a043b94c2998522df23fac6630fe9116e22d842e8ab3062c0af87850ab1326606880d50585030e0618b70974b2dcc0978ba50261325e339867e918f231c4644c95817a068c56b4c8990920e161c28c891715324e20a8b9d0c4207ec6d84c9189ea2d7c1034c8f94122b8448b4c8d9f362df442a8fd510ee17ac58b85fb10ea) (ReplayFast.packedGroup 6 0x34d62568ab89a2b150448149df8fc6277a685c035005934265bc843912c90f6657d8cf10f1a0f644248bad08452ce631888771671341e26182fb15251bb65f387fd18a61bb2682c54d16f5307e5618b7915422b1460f4cf5964a2dd266acb811272239a661c59f1a1132ae3718cc49913230c4e24c778dee318642086b8985b2e045928cb497cb2f943d84c15817e2dca608cac314262aba601c65d18aa33d25f6c07700ba04125f0c45d096d02b605680ab03a905d643885e482c705d40b0c16302c12ece5c0893919792eb65f58ece8c6318c45d68b7f20322d5480d46318c622dda5d6d0190b42406a43ecafb1bca21f25c8ce110dcd2c5e5c08a1f0f2d28461418a10847b1fa411e8b76945316545148cce95f7376410c8dda90332ddc7018e0f1721057e0af863310312ace6228fbe918b22fc46282c494871114630471b8e661c6a4a4c1b31291025642186b680f302541c88078947f212c428499d87e62ecc1fa42298b3608a211cce17047238624c5c0cd034209dc5ab4961851e036430a490596e201fc22280fa91470a3c0d78277017e16fc1384869851e02fc5b044158f1a2dcc6968af9082920761628c671035206633589028f1f0f843c6cd050186341a382cdf71c163452369c0971a151ac63028eda8d57250c601469d96fa2b0c3d1462b8f1a1e3c16245e596f6274c30f45cf95c628245594389871217b225ecb7f11e20bcc60a441f96e6167c04b83ed16e603f417582f309c6107c482447180622eb2212c40b133a1ac220fc63702610f8e01f803d08e10e6e5b881371a4d0d461ff808d10510786771839b1dc9077677886971dc63b9468b8ec312361fe40dcc6b91c4238d20d8cee319863b920c5c18b0b9e2dc20c5cae9184a367c1aa833f155a1cd40d8841f16ee177c6ed8de510fa3804638894f0e6e2504716867f154218ac678818b1fb634140dc81e116e2346c1f08b731a5a09dc66e8af91926378c6fb8dfb1c1610944b0835115d22ab439a81b1083e2ddc2ef8c71129e062c4a08737037207846128b7104ee10944b08b730cfe2a842a8856307c607745be43e3897a00f45bc8ac316f90d4680285d90ef62d247d985e506a22c9c5ba435196f63c34306838b1e960d445b8803d16f22b0c5be43519782073c227813509c60d445618b7c86a32de475d844505a22dd46f5870301ee1ec43848b2506a23b940858f9d1d9e3f1c1f145e5954217945b88277007a2dd45938b7b07f6111451945e596f22b0c5be45cf817e2dca210c0c3088e10841d941dd836231c44a7841b088e107c5bb8ae9155a1cd42ef818b0cfe2504612873705ee06e45b981e116e209dc21289610b9e2c7459e8b450ac6154414d85e51f66190c6d882870532367c1aa833f1bb6379443e8d0507c233746f18dfb11262be468d8d2d192637dc70886e7113238b471c841d08ae380470581dd154218ac6788f211fb62b0c55d8ac116f23aec222803d0872110422686051e161f4c0e78f4b13961c7c4f2863d1f361c143be8e211b8a38d441f86b910863b0c35b8edd0d2e1aec44e8f0511463c6479688bd118e234c34e884507b23b3c6f68c43005a0bcc3f0840f0a4223c42eb469d99e23bbc7818f1510b63ca46568c451f7e3f4c43583010bd62c5c2fd871510d23f3c7dd8fa516ca3cfc7a08f351096103c64445cf96ea2c945be45638ad6158c13344bd8f8e28cc084811301cd10965bb8b7f0b9e2d2414d85510d3906e65748aad0e6a06c420f8b770bbe31c44a78737184a250433f818b084a2dc413b85df129e2a844b084bd16ea253c4b0827705ee198c4d98b270ab6026458e87c50f6e2f9c0e6803d00622de46558b5901f2170435581b8897b2dec36984bd15862df225ecb79007a1f1c3e48bc1039e01b425e805905b202645b9854d07f60bac1c5881907d910962128b7c903303e44e046d5871a0b0a355c0170d8118ee1c78434884b2dfc57d8b490e0228dc30e441f96e6107c05f8b70813f027c112441f928206c46388ae9155a1cdc4a78735051e2dd467f8b7104ee15442ec8b2516f90ab615683ea836328ac33f81b115862df2156cbed07d9099614782770aa209bc5ba82190ab506c6515818d031e2e4c4a081b116ea25341328219042e20b45be426596e60994147826f04ee2dc2132c0bf16e106c65bb8a2b16ea1e240d88bdf164a2df20d8cb7716ea1e244a68b7904ca28ac4a08ae9184a2dcc212867f031a063c5c981b1083e2c745a28c2d154205b45b88277017e00f42a88bc1039a2f9c5be8abb15820ab4040849301ea03fc223841b0212138c31d8c10855b2dd434087b70fc21f9c40c86d5103a0ab435544358a9a0fec1f8808d05b110a635d8bd8884b2c945be441f94562dfc4458d3c86bf1c0453d426596ee28ac4a688d116ea2c945be41b1945619fc5748941031a063c5c98aad1a7606c469d8b7916e628ac4a080d9031a063c5c980010b820e74132831b11da10e45b842658d822dc20d8ca43050a2534515800116ea10a469a8b7516f22dcc06c828f04ca107c21a81b10ab62dea132cb7916e60364147826513d60b4c5508ae906860d2c01a835f148e1854212809713150d7e31b835f11fd10a65b980d9129a28ac22c8a3f0ab62c9c10c87890e262ddc2d1828f012e31dc052833b036208ac2148be0947f0a141698aa1129a)))) (q (q (ReplayFast.packedGroup 6 0x229476b8b770e12380457c8d2d06c61bdc42186b717b6350c78d89eb1e423cb445e885b09ba2de46a88f4b195a1a6c42287211186133436b8af514fa220c430877105c2246c7728849023e2d946528b7d158a239c55c49839a22272a473c5131d9e3aec716851506c61bdc42186b7108a2dc426684dd0dae13645048b631f66235c7df8fd31f36192c170891b1dca212408f8b651f4a3eec7e786bd060217ac52f85fb0e2a215c4298851109630247854883817e086436148819236220a430cb7514e22ccc5be46ff9ab6239c5be411f9e2e3ca46698afb1e7d03be5b884dd09b22bd45bf8d59023e230c07789d30aee2dd437f8b730aee0e74060845915ee2df45048ba9127e12b237fc98313861a9c2568ba916f903be461811f1ab22dfc5b884dd09b22de40778b7716e63544688898313862dd437f8b7c8e7b07e413e81ce8dff1e0c353890f095a2ed42f3c6ff194507ae0468ba481df2dc426684dd0dae2de40f588c31ab2137c2cd85e716e6025c14e80ef023e230c5bf8af51a9a2df2077c9651a2200f420d8421139603bc5d245e789ba34220dfc04d017a06fa2bbca2110c507ae08f8b7f0e6607ac6748b7c8aab29e41614261964e33ea0f5c11f0e6635645bf8b71099a137426f8af516f226f45bb882b0e0227ec0e287690c6e2dd42bb8d091a22260c0f583b301861aa456b8d1f0bce2f9c2aa8bb483d72dfc08f84dd16e22bd426c84d71ab226f45bb882b0e660714380876916ea3424688898318121e0c4fd863709be1cf40618ad71186272c6a388f909a634f42fa81eb0ada098424f82e105f221845da473d89ba2dc46848d11076515de5bb878310561ccc40785590e522ed463e88cb15721cf444089df0aed00b6019802c95530e7421c80cd085d26f66ac821716e235644518b7281df03bc4de49cd812e04aa4decb7301f227ac09784e317da03941f64983955231f44e140ef81de2f0242fc9eb1186272a423c9d3117227323c6cb7d10e22b0c599865082d3211c1ec884906f23ae208fcb7109b2047c58a8b72823f047c3c68b74823f13745b88d611a2209dc6ac8b7f099a137c57a8d690e0235ac10c821716ea2dcc05f85510536047c45c816905ce2b5c0188637023601441a2876303d62aac397885f0ef105a66b08d691ab235ac10b8b7516e22dcc26e84d702d2137c05f82770aa2047c45c829b043e08645bf87011a221afc24f82c701fa260c33387e50bfa082c6598b7c930726f44c14a4599962df20f5c7e503d505a610f8b131a91047e0a780bf043e09dc26b84cd09ba137c57a8b790dae291461b803d023e14b45f38bc10a6205a40b34a45843e29141a3849e9ad72dc413b84df09b209b45b94d6996e235645bb821711462dca6b3c8451091359605f8b729ac70e7421c88ec9ac32dfc6b08af50e422df456288c3157135865048b7c9abf1e143c382c490bf217c51782b69abb2de421c83429ab72dc413b84df09b208641368b729ab32dfc5c08a1f1ab232d45ba4d599702287c6ac82190ab62dd26accb7104ee137c26c826d16e5355e0958b72996b2e045938cb49aab22e455c423d9c2e08f470c4833906600226a9c6d316ed220644088609aa30e7421c87268db31bec36c468390e21a0a6a7c82b1015352e6a58b749a9b282448b4d4b96661bac3404d478b2a351c5bf4d4994f21afa30ecc210c39351e3808a29105623e43b04c939b62324a6a2c70116fa2dd45998035152a07340e7863717ce1d8c3db84c90efe277a68ec72f0df6347268ccb810b2a2404678c6bf0ad9332e4cd8982997312b45d44c93974e2e62646c633195123764338a1511b9314643388dc9637234c6228b1a9847104416c840b9e6a102c79b4ba9958622c455c4b998c422c1c34a461d832a066430e4a039d9e3b1434b8ed71a762f6c78c8a0296373efc7d28fd31f76332c59c41739e6a3cdc2088c230c9505860b981609037219c445881a910b219c32947798ef21dfc170461d96fe24743f8861d110a1be41704a039e5a350c7a18f15140510164238848804b0104012811d178220a4073840505b126064f189810fce1f5a58cc91b05c129161a386910d7d0d6e1398a44868f2de401a87b306b60d1a244c85109122bee3068f0a94f3127c3484a358c660f6a501cf29195a3cfc6228b651f7e3e947e98fbb10ee3f3c2f586bd14be21d643a85fa822b0d0c1a3811519711e365998b7c87c31e341f046318c623462219c631194a3144219469595f61e3464945a98c623232245ccf115f61e34245448999e21e3457d8b99091216a45018b190d2a3d3a46dc63111b527e6678863114f10d8e3c68afb06c51ab631889f88d4b18c45d4434199e22bec3c68b99146a2c6458d83410b52280c35686a4909333c4424436995f61e345cc83688b931e3457d85c8914b33c4452460799e2181a183c78d060d11be678878d15f62e6423748478f1a2bec423483f8f1a2bec41f45c78f1a2bec2e3461999e22bec3c68b990c31108e3c68cf115f6108a5d3c78d174d17be3c68afb0bdd2e863c68afb17412e763c68afb17390cce3c683328c432bec31045a595f61e342d2487f95f621fa005cafb0016379c6ff484f99e22bec3c68b99109d17ae31885ea8bf718c42fd4d4399e23c0a6a0cafb1bc934fe57d8de29a7733c47824d398e662b0c50988b10c05) (q (ReplayFast.packedGroup 6 0x19426b4cc5f0aa2032435f4d61813217f2132c26511722dfc57a862b16f935760958b72939b27345b94d1798ea099a652c29d0251099657a826516322df2132c73304c904ae04b829d02550b1e0d481ad058e31d2132c26516fa2bd463e46ad833606540cc8b8e84cb1cdc3568b7716fe2df45048b7104ca2dca63ec8c319692c664618cb48fff32947df46ad8d5a2dfc57a87ff101231f44618aac8fff2c6435687ff16fa2bd44618cb496331ab45ba87831a9e1ccc356491f88aa0c3c554427384e609c2356cb7f16ea0984356491b9dc6247c77243839dda3b8c5bc8d9f08523bb435b8ee51086246c1c18b1897b31f9c3db468185021a0258cc9f50b8d1ab63568af516fa230c65a45e78f0a179a38acee31dca345c58c42c7893e0b1a356cb810e2a2f5c10f822116f22dcc3568b851aa22dc2356cb7f16fa19347cd8ebb1c5a2dd43848d9f06aa0cfc6a08deb1bf22e0410b8e011c1e389471c841d0c0a2f5c803887d11260d9444d8fb11e423f6c7a58b711a360f8457c8cdd1a7e37d46368e350d723b0c34b8edd1a5a34ec44e8695114a1bdc35688431a861adc214cebb08522de238ac73717021c542e08d5b16e11c567a58737200e3aec6cf8355067e21f46a08deb1bf2224c716836511362dd43848b7916fe3f6c5be8a0916e634b41998cdd1a7e37d45c88e39083a18145b88d1b04ca2be434a8e0118da1bdc71a88430d721adc76186bb0d2e3b745ec8d3b113a350c452871484cb02fc1324beb8cca1b0a5edcd4317d62f6a6adc0cd0d85356676b8b3e9a2311fc6884d4993a622e44e1471988b21c62203cf351e6e101c2078b8a937b26f42974d4783de36c26a2c327162534465948b7c99a711646694c6f835a06a41bd8c6f18e933ee71c841c99d70a8c1504cdf9f8e130c7e44cd38b2a12545d188f083172de401e8d5c820b230c509818a80bf017c0824ccb9b9a34fa1a7c34f068532d65588c53155932865508ceb156931be5c2890098572a8464b8b7c975f0a3c13749fd9702284c4fe45738ae62d3a318cf9b1e423cb445e88c716fa3c5442d8f29195a18c246dc28f0aa118c67cd8631188a3f1c7e48a6711b613140b9c17319152e8e1d1871896c716146e24b4f893e32841614b3f9dda350a59cc03d06890d3e1a787b095f7274c5da83b295570d741b386d6868f2de4189834694f302fc5b94a5f807e00f43d042039e6a3cdc611840f080e080a185c37106151c6604983ea8e1f05ec38746f98df22a0c37487e30e31108645e8f43118e32b42104a2b8c421bda212c45916e5104679a8f370822109238acfb116fe2df47cd864d0ff517ee38a85fa93433b1476b442593421092501ceed1a863c5208bc1170242074a4fcc8710d3927d66e18dc517860bec3bc49ef9e42383c52e8e39083a18147058e21113e3b6c71a8ef10d7234ec76188a51dae27e24dec2a1055614da3fdcf211e361fea4c1cf291915239e5918b1c90c338d435c485f8c4237dc705484187ea01ac5d7482185da0faa052c09701491fee79688bd10b6231c65688d3188a3efc7e9886b16711bfe5508ab48caf2e0467f855a86970d2c5bc46479186062a163c2ed058d18ae5048b2886970d2c5d183488bdf2b045bf87fb0bf22cfc3f6455f8bde1ada069c0d3012604a2210c8d3188a27d4352441f969e27ba181ca390c3d0b065048688825f11fc08ac68916f900960778b71099a13745bc86d7004a04542af8b7c822b34244b28c09088e113446181151396270c20d84210d4e1aa437f859516fa27c44f28b730e66144428384df15ea19cc55c8abb158204bc5ba8b33050230ac4068c370ff62f9c1818bbb0cd2195c16087b6825f107c14d882110561fec5bb8303012e04ba20fcb75166627c44f28b730a2a1ccc26684df15ea107c3c1862b16ee321c433809701fa23e430f864707d9107e5ba803d1a3e09dc5f38bc10d1a1dcc3f3866909ca2ddc5f68383083d1bfe5c08335196a2dd2097cbbb025d191e12486470ec9157e5b88b73004a13645bc88c309ba157c6a88af5122e285450b8bb51a22270a2eecfc71a0e3f222afcb7116f2230c01284dd17022dd465a855f14562ed45b589648b532ed467b4589924a26da08acd091a22217a012cb7109ba230c6848d11139613745b885dd18123c2c75d83e110f20cfc43e8d4101de14546d88db919be34fc6fd88931c5a0d9444d84d90dfe137c2898b79099a1b5c684803d04ee2f045b98deb1bea2e4471c841d12562dd46368b770e12380468d8d2d15f2324c37b88410d722e6c7678edb113a181c76186971a763c6476b88430d6e21147778d431e2a3cbc45e834500be09b44b28441089a144405f835b0e3e2a1c14d8c6f1e863d2c656869b022a1624110821f0432141c26b8af501f227ac7908f291e7e2d9465288d7004a0e842b1849f18ae401c08686690b522aac7cd8d4510c116a6803805f18de2bf42068849109621447d38fc10b51009613b826d0442087c05f835b12021b040128c5691070e8462e48619f66280a2eec6ff11862de45b884dd09b22dcc6a8898309b22dc45b980bf0bba0a6c54345dd9d760f8443c833f10fa350407785151b6236e466f8d3f1bf6224c7168365113613645b886ff09be2dcc6f58df517222dd405f85dd18da38ec20e86050a263b3c76d889d1c6a1ae476186971a76) (ReplayFast.packedGroup 6 0x2de2419c21711451fee6618b7e845308a45bb419798062e020afc15d02bd064e0cb81928f3b05b464344b1803e12c22f3ca0f0bcd02f63c28d1c805b02f401646ed8dda2df2382caa119f116662cc8b7e8dfb11dc4c840578c6e015a0b3cbe702cd07960de81e48da706b46854347835a0d1a368cca916f91ae601b813703ee011c03746b7886e1c32352c633105627ea33ec9d316b918965bb879d0cfa20ac2f143618c4a0d8234bc67d136518c65d086b68c1f230c55643c596ee2d4c41583c4845b20ac3c1880a80d30894034822c8b932d34419442388461ccc57a88c3196a2df22bfce2118c107b60f687048aef172435c4537842e0a3c36845318dfa118a297c9130c5a242a27fc3590aa219f466044a593022dda247c9eb12ad122e63a86c088e30a3c10b86148867274c45c89ca88472dfc2118a1f022e2d1c2198713164e2dd2219cb7f0846287c64e811715ea2dcc5ba8b7f168e2c9c5758b1d16ee08642cd8b7f168e2c9c5758b1d16ee1b4c67f81830c1d0c0e51b830288472dc45b980bf04ee2e0457a8423051e154439b8b1916f9108e08b842316ed10a65048b7c88472dfc3808b5316fe2bd444887f716f9102e4658bee87c32dfc5a9888f1442333a1e2c701166d037653680dc83a70e6c2a6404180820b620e8c1d3173e074218accdd1a7d0b1e7778d4285072dd4374876d05061eda155cbe70f6d09962e0891e822f2df408b8af50e662c62100c6a7197d07be3998d4e83db35c47104117822e2e040828b7c83ab0ddc1a6411f85d61eea08bc2010b82045c10b896116e5045e10085c116e2033408b81ef1481045e1328201058e3b3c6cf8355067e21f46a08deb1bf2224c716836516ea2ddc3848e011c1e389471c841d08ae07b437088a107c2337469f8df518da38d435c8b9b1db63bc469d88a516e217041ce83151f6616547908af5022e07542478fc70556087c1108b731a5a2be46b983631d721bdc76188431dae1adc77688451a86212478d811f1e5a22f442d80dd0d36234c1e2838316f90aae2e0856d07062df20eacb7504ca080416381ed022e38b46f583e119ba34fc6fa8c6d1c6a1ae45b88e0116ee2bd40ea82ab15ea0e0c5be42ab8b2a3f6c155845916e50aae1ce8571200e088410f8db11d9e367c1aa833f10fa35046fc88931c5a0d943848e0f1c4a38e420e84570dc222845cd8edb1de234ec4528d1b16e21704790806b07ea0eec7858f191e5a22f45b98d2d15f235cc1b18eb90dee3b0c4218ed70d6e3bb44228d431092216c425811f01ba1a6c21984810556122a1e2cfdb200e1a947e98fbf1f363112155c40b1785075606688b10b8225cc5588ac316f9045e5b88277019a17041ce859515ea11fc24a847b08fa2df4561887116661a24328873712e62f9c36085510442045c0188471029e075429780b10a6214dc1e282ab054211646b983eb09fe042421d87c683db108c5bc826504020b1c2e0839d15ea2dc40668277087200f43e384a5043e08846378b851ae615444808bcb18ae053c0f68428894b0e742e085950ada04145be4429816626f2211cb7904ca08042e0839d0b2a125423e8b730e3235cc5b842c7873a16541798b7301b21c641638cd31a8a2dc2163cb711a8a0b1c4e489010d7d0b1e2e082c68403080410b8af516e209dc4618d6516e60a3c1378737196a2df2100cb7d04022dd41328af510e22b0c45c89d30afe352459489cb0e6e1cd40618b7116e603e4339827714be198c49f855119660e3c2278bf5021220a21c1c8b914262ca2100cb7d08523b3c75d8e2d16ea37ac1f08cdd1a7e37d46368e350d723b0c76b8d9f06aa0cfc43e8d411bf2224c1b28b770e1238047078e251c72107422b86051db6227470581dd1a76229468d8b7116f23d2c7908fdb020a401c2528b731a5a2be44f486951b621bdc1c188431a861adc78d88451e5a22f442d8cad0d3610cc5b2811f084621246e18dc51476080420644a5820a401c7678ed71a362de413b88c316ea1c247a583151f6609947168deb15ea3f6c5eb8d65196a1cdc1378d4716e634b457c83831a863c6c2ca8f9b0c621fec7858fc7091e35da24cc45f174510a65bc8b7104ee367c1aa833f10fa35046f58df9112638b41b28b7516ee1c247008e0f1c4a38e420e84571d7618141bc889f04ca14941798f4b062a3ecc2ca8fdb07c2337469f8df518da38d435c8ec30d2e34ec4528b731a5a2be46bb83631e161bdc78c884316fa1adc2148d430c620414803431b919a232c654431584ca126418a831b073a17042678a1f0c8d0b1e6ad8b6d058d0c6e18a821704ca12942ca8b730da62bd446189cf16e209dc5ec8b7c862b0994251859516ea2bd418a8b730aee35e45be42c794920b1a18accd90b820e7413284a3093216545bc8b71019a2dcc6a88719062a0c6c63786c09af3274c6b783590cc624fc659838f17ea1eea6bbc38f19ca0ef43dd4681839e2ffc3404cd996ee230c57a89cf16e209dc5be8bd999b2230c5048cb5121e2adc39b8359183e2f9c5ec4cf3817e00f46798573043e2db2685c0d51a15020e04186ca97b32dd43c386631666259c5608bd8939f273c4f289ca9aeb0a541384a4596fa2ccc5224d73970a358a6b8c7091c0535be5618a09156935b631986228f9b01f43e64d6b9586173a0eac1d516662df20eac1d517ce))) (q (q (ReplayFast.packedGroup 6 0x4ec07781af1ab6088410f88e3178e053c06682770a26220c36080310f66043407f80b300520a8402b805b0551046e022811b01dd15563308554821b00c43d9810d01fd046e02281af004a0114457851712fe011426e811b008a00945bb8b7516e209dc45789d310e204ec0de893f132e133456189b314be28540e68be712a9269e2c78903932a269a2c7c54113fe18b4481411b8b1e046c5b9458f96e209dc0128045115e14442838bf916ea274c438813b1586297c5e08595071e26f45b9858f017e125441349bd937a2dca08dcb7104ee04ec022802510e2220c6b484f7115e274c52f826d0442087c35f811b18ad26f605f83fb09c603fa4d9cca905ce220c53c86c093231cc450c4981982617f24bfcac30e66352455c86a90d4e19ca3bac927180e0b1212ac4f709ea1e8c32882550575190e59186428ed31c040e287690eea0b820ecc1d90ecd25863718650804b009402249578d7e09dc138470f96ee166c10d870e92531ad40f640f5959224a4140808101e9237639882c50c6620ac33c413196e602ec09848db97820b623b9c6a90d4e2ed44938867181d11b65bc83191a110fa61f4846c8abb2dfc380855c8d5b2ffc3b9461d96fe187435648bd910e1fda3f5c0fb11ca297a3bbc5fd1826267a3bac7750eee2e322c4c6d318ca1afa27eca15109112f613b81a11ae912562be849488430ccc35743a99db60e9e778890081b70e9c1d480db1a2d0c0e1ce88da83bb06845b3404583ba011457a8733117232d20f2c03d08721f220eec13b022e108c57a8b71008a07740f2830315ea077406681e50d86272445c8d11097a1b045898b7286072bd4066827704d20a6c5ba8cdb16ee1b0c45889e70fd62994331852313a632ca0f2c737116232d20eec9d3117227ac4e54045808a1ccc57a8b18808b2dc457a811702762dd40228a1315d62ddc0ee8cdb0e6e31f20eec045022e2dd45098aeb16ee085c5b88af5027633dc6818c7c808b2dc457a813b008a079409d8b71008a2dd457a811716e62de401e80cd04ee10e43e387eb05ee077465a88cf117907965bb8cdb0e6e230c65a41dd819a10e413b803d0e6e25cc134821f021a044c5c28c57074e10ba022cb7516662dc413b878f16f200f457a8423022e04ec6cf8f4b008a2dc40ee822116e62de4211813b19e507762118b7116ea09dc08b813b0606077413b8af503ca09dc5bc88cf06360bdc3fa8b73018609b43698b6d18ea127c54c41e5996a1cdc4ab41dd96ee09ac5b9404599ee230c4f58d65196a23744e789cb0e6e079422382690c2628946a38b770d5e2dcc022847f156e13f460f87b117ce22042c4895e808b3aec7168d9f06aa0cfc6f58df904ee230c65a87370c2638047078b7516ee1c247128cfb0c0a002c449891f1d9e3b6c44e8d1b0f1e1acc2d18df51c1607744528c6d10c23b0c76b8b79007a01b43e390070e0e3f6c57c81371a5a337c5ec8b991f663e6c37b8095108a0b1c48580450841257e4ef87b692af09b45b948db8b2a15b23f5c0bd0cd632d446e83588277136409d470d9f36214a382c38f02060fc207fc0ff0f8e113c040870c8dcf1a9c5da87311a49190e5058c268bbf27ac6894131812604c20efcb73039e2f040fc81df03c6162c09984e317da30e22aecb7f16a622443fb449596e20f041e3857b177603ea1decf2f1e850d1e5a8895e837b274c2f2814b981a1faa09dc13b0e662bd458c8b7c8277170408b8cf70186230c5b8827715ea2dcc5be8cb511b60d1c76785c1022e27ac46189cb13a63aec7168b751b3e346c3c786b316e22bd467b80c304ee108c20a85a316e6190c6968af906c637dc6f586b503da21847618ed706aa0cfc6fd8e110dce33ec302800b1126247c76d889d03ba22940a585b1088e2de401e87c7027204ec38f8db10f9201b44e78f4b0e0e3f6c65a8bd90e6e06f47d985510bbe0a3c0898109200e380437b8705108a0b1c48588a91f36231c469887308620f7c43a886b1fa63efc6228cad1e863cbc0228f1517f612542ae8f0b077a0fda46dc7370fe7236c5bb40459e5e3c542ca80451e15177e4618b2314260d7442485de8e0b367c04a86310fe6143e5b18dc2868f17041a389d31172045c4f589ca892f31d42a843679f8e30cc7e443478b82230c1b38347022d0d765a58ae4869f319424d82c2868f0d744f5834b13ae272a022cb71088a01143e483c70ae10c0e57a842308fe0c0c5bc830f0b8211f423d80db16e2062c4b986fe8607108c08b834706062dd21a3c423092e2de45b98b77051e1b4c28788f086072df423d847d08fe2bd405e8957068e11f423d8b7d017a255c599847f15ea2de439b873516e61b4c47882f7197e0d646158ab70f3a219c5b88277007a307c24d834f0dda275c181896b13950d1e3248705197e0d1c17b88f092af19945b844bd874e2a62252caa10b9e2df2246c97f13da1292009cb7b088a1232007c013001e12f2498c013002a338a44cc011001e318a22bc89908ad0d961b284569137226444d491f86ca226a218c5eb08610fa62f583e8914b34ec452490b9a763c6a480cd3b1e310f561ea8d40867f0cfc6a0441d9c7610722d1cdcf1a7d16862d08b7f16aa168c5bb48bd8b82358a451c5f31a5521f66638b808d4b1cec35240d381a62dca20fc839083d206e506881a909324c462848439486) (ReplayFast.packedGroup 6 0x207c36647b3964e149a305c60b16f11e1659987848f432e043c8855a8f0b2df45688cec8e7b2e043c881df964e077a38ccb810f3e32ea38bcb7f030230f236cc0f30db119465be84c1958a284c32844bb898212ec5c546d981c61eba36bcb810f2232f2368c92f12051b1e35387f4870323141c046a5942a2ed215dc6350575052e2938523029519e65bf85951a51135e5b98055053a135a1b7c36f16f118763ea87d7185e2dda1b7c36f115e24543e7461595163f1a2e7c8c3191d164e5bf8595160915de2fc8a7a8a37164c5f0450b89ea1b1a007cb7f0b2a003a26bcb7308be2732266c455085d132e45884a59586282469a444d9bd637d44948b7483bf197462c85d88277388420e40ef954210a455b40258276009457a80ef09b2077c5be444188fe2ab21d4c7f1184217d209dc02516ee04ec5ba41e98c0a0ea20accb7f14121872012caf501de05640128b7d03bf24dc49d815b895a2c6208bc92116ed009608b802516f9056626684cb16f2129457a80ef022e0aa449e81e90a362f344978b71007a135c26e84410dae05640ad858b0ada09dc12d81de88832de428d850b179a13745b88965007a1104226873d1715132e08b82a915ea03bc0f48b7d0a2a2dfc57a8a09126e24ec65c44a5822e24e4154411796ee2dd408b8b7716ea2e045938af501de07a428a84a516fd01860308270894b2e043cf8b49162d10565b88d1b08290ac610c861481df07a407785150562230c65a8b7c822f2e045698939022d03be0f480ef16e227a45b9414f865a053a244cef1114903be5c0893901dd11be04a870916e9108e237848881df03bc21143af96ea20fc1d7445b8dc23aea09dc4d902762b4c08b43af8e120252158c2b1127624dc1ac42c193be199c3db42b196ee0ac45be41e988b60ebc16084a503d224dc1ac8b7d09b207a45bf8af316ee137c5ba44a585822ddc252878316e912965bb8b75075e116c16081e9126e0d643c2830904322ddc5bf8af30e0218cc5b987610536185405f8b7088af16fc49c8b80863732bc3d042c1875e2dfc22b8b7715e60b04415845b127624dc398831b0cf1115e22d893b058224dc39883af16fe2ddc2668b7108ae1a9436c8be71a3d115e16083af16fe116c49d89370e622de46748b7c8583116c38c82c1075e2dfc2bb85bf15e62ddc49d8b7509be2df218dc8c31ada31c2160c71708b60ebc5bf8af305823d2c2658b7c85832ddc3688b751c5a1c5c22d893b0aee0ebc5bf8af305822df46b7831b094a2aac5b842c19bd6367c1aa8db11b722ddc69683330d5e168c6fa8839104a2dd43848e01067e37e47078e250016225467d84571fb624e4803892f16fe1c047d88ecf11862df47cd82c10c9a28242e78ebb13de246c2f746d1875e2dfc579857708b62ddc5bf867916ea24ec49b86330da11c5e38b829b16e61ddc5b847178e2e13d422d8577075e2dfc5798b770cf22dc468f8be70c661b6649d83090c461b6238bc7190aee0ebc5bf8af316f21ecc2df871714122df2129cb7716fe1c040e286df04a61f6a3d9c3af16fe2bcc2bb8b790f66116c49d8937075e2dfc5798b770aee2dcc5ba8b71017e2a1c14d86790c661b423d9cd6f16f91dde05f8a868e33116c49c8b808aef116c39a872f0611034611080d10c29159e76786e11acd094e102825289bf0c6c65a43af88b6137c1d7893b126e1cc457a84d9118632d45be43af96ee116c26f8af5126e24ec398856716e224dc49d8731127224f441584dd075d159e58c8b7c8a2f0c646a8411588fe04521d7cbf91a320b9c2b383ae825f04bc2b644df88b62bd449b893b11860d6426f8bf90c91137e28b845b126e24ec1ac8af509be16fc63e8b7c89bf2ddc22d851716e2137c57a8b7d126e24ec1ac8c7c89bf24ec49b8359127224f413b84dd09be317468c8d6905ce0ebc14d8567861218dc2b3451788b624e45c044db92f62692265c9bb126e24ec1ac8cb4897b0a6c6708614892b37d4636400993da2d4441c80088563009466442538fda0ac412982e088b70aa45bb8cc916f910c621883de881f22e455841d9936e18b40ec420d80061dfc10644018d7e04320a7c32b029d0f8e2a28c2687a702fc5b942a9804a2df20dec77f0ec506ae5bb882b0f06015a0a7c6bf1ab504c66308d710aed046e20e8456808b294415d861e804b0114012851501dd043605f84bc8167030422d402997363b6a012c02516e20114014405b843a20d2014c83316e5009602280ef16e6011428b802510e22dd45998b77005220ac3c1851300b6165408d839d115e14442838bf916e2274c09d80c108b202cc21b83fb15ee136c26580ff021a25642008829013204c45bb8b750f062ccc438870b0fca26641408811101a1f64519849514be053c413413191920f8c13b8a328167046c0228517004a21c45ba8b3316ee00a441587830a26016c22c8595073a22bc288850716e204ec0de8985016606cc0d584db0e6e220c39382c30876024c38c83f101fa103c3de8bbb0c6e04c2059c02513a62dd44cb80811666261443881bd023601145bb802916e20304457827703ca02ca0a7cacb0bc10436599887112d2020424a80fb07a60ff45dd40ff84fe1742059c82b10e2145c2668ac30e661e2c52f8afd039d016e45789d313d6269c02bcb770dea1f8c3bb402982362dd45b88025008a)) (q (ReplayFast.packedGroup 6 0x29a4531832f04222424040854119ca2de25d0cbe3185920e65c0893910710c6e5bc89d306352e7e5be86eb158a0ae25cec7dd01021f22301c8c30c051b0e63a86c288532a842148ab89733287c5708aac97072d943068f3e96df086462f4a01948e280257bc38b15ed2d9e061880704dd239e5c08a130d2523065a588e689fb230427e48e79266284c47347f78b4216543fb4b4d872a02ca590c29d00aa07c254ccb7109c62a6416c4af1985a2dd2576c1a5159d2aa600f8019199a24e468285f28fa71f4c169834294a300d45e041298c6e276c09443d587aa370c19f83551b3e2f3c6e249cd88722732020c04116e517be62985ee885b31fc216413182622dd23f8c30f0fe1052e0a58b7a8ee724bc3b941ed973a07b2029c01100a5036e5f980da85070a0c5be435d928a0d724d3c5c115511a8659086a08d031a045be4981941a269a3a1c3250e8524d65068b4c8cfb06bc528450b925e19f208ac47302291126188850a81df13d407740ff889203fa0f2c1e516e11a5e49a869686070c0c5c045c995da172239dc4f5194105d60ba8b7a8a5b2bd429645ff970217fc2b6469197021e5c62785d8873331ec5bb405b8732016a282c72d0a0902e603f80b88c932ddc4c087da864f0e8434840cb864e032a265c32919cd007600e8019178512a6011801f178510b639d84ad0e720c2464240e1818e0384254403f807e1f22215cae11751109e57084ca863b10b45b9842b063a0cb41958a47084e1d3c13b8b70884f06bc18ecaf116f22ba42158427085a233c53a864915e22de418e8a1316f91926267864912e62dc218eca75085610b418e897316e12bc6467842708562bc45be8b63942608ba578c4cf02322df233dca13185919662d0867a81430b4c166865916f5027e050809e92ff25fc5c042e385920b8a555cb7909ea00f4222865506222f0460482cd129127be3c88b250f2d265e5b8803d15a5216609a885885cb2ba468a42cb85960b92103c4f5040d0f361ff83cc91d32b0c01e8b7887a301f45ee43c989ea2ce202fc3c900be0f4238ccb81128a1c6462a8b82911b2c8c4f7405b80fa016a350c0810d4100e65bd8445007234da340c6eb164a1e9a2d3cb7b071a0b341e745a5802e004424f859b07d5095607c8459138908be561867e8223332c3a3831481e303c425440fb853e040a039c0ab176a1aa435388e116f62c8c4338cbf00e630a45ba40ab96e62ed405585bf00022dc407d80fd1116265a07dcc0b16f206fc20040ab8d52163435388e116dd01ce354858d16aa06045bb879f02ee05f428a8473034a1aa42c68bb50d4e23845b88b5d17be0f8c039818116ee1e7c35386a911c22f7c0bb81a516e62dc4061838f07f6138c05581a5176a1aa45b98b710186302c5618af117562f9c2a688f303a60ff41fc804703a209f4099829f0cb502ae5bc8445007a13d407d8aab01021a02039cb7b0f3a219c07e84b3045e2ed443381a500021aa42c686a711c22dcc5b880c3037e13d4161849f111a2e8c0888b75083602ac03988e8845f2de45618af10a96274c0ba822f0b4e011412a85a5159123a647482d896bb2c945ba4b558d4e1aa44708b6e8b4f1a9c5da86350b4d06d650481b496a316845a5856c969b21946074b2d8432085c2a34b2997021e245a48546957f2b8c50f8abe8f4b1c1c78645058f4a141242bc85310ad039e5b88039026e1f1a020c0e7008219b22d6c9eb0b592bc63538af08d471e443514b1783260b82589c0f317792bf65b98c49058601340994af383020a741184ad396e22f045694aeb8d521a9c41d4ad389c6113a41dc545058a163441d4aab96e207cc47784e3153301fc07d4a8b91e6004a3ebc74b0fad295e2c68cd692632c944708b1c8cdb295c5b9407396e204d449c80c30d4e2ed407d88e110ce01cc44640ab96e21e445f380ab09c619b407d808119dd024e04989308f9b312464a87cd058529e65928a78896312c411a823b171529e64a28c009423084450882e094db0a0467245f796f221c45bc8ac30bed23c65c0859511e215c2348c4830d2129765b8844500d9294639b81b595c62ad203bc07700ce0fc2029c1b500a50f2e5bd8c41079520666fa88191c22297224bc277092d290e0c187010449290600f8019011a15341f8455d96fe2bbc2ae4a3793d6230c44888fe84eb2dc413a844e945f0e3417887ba81730ffc04681350171288627180fa93f327e45be4743919e0c3c6088b788b4b2f9c140803f0e8607320f6c78f10f236e46658df70b4a07b45ba4a1996fe0bc423a87fa93df2e0449c85d8816710dc05949dd958a2aba4e6c9dd086e01124dec6e3145d04c62e3813083d72dcc09a81ea8c63380c318409196e6024465249b796e634b457c8ba68acf3ae42b349b388e6344249fcb7b127624fa21ec43d16e1269e445892293332e042c685d8932f11cc61f4227815e029c113497f8f3e1dea4bdc2190f221b0a1bec54d06f925663628ab892ab0ecc4e588bf917e2ed2494c9d51659248627a8b108e1b1c347e8491b929213d427547858f0a2df2464c59505e612643a5488396f22b4418d483997022c8c41c467d915e19f2364cb7703021b2241cc8e10bb1177e49785de8c372de4458861a906b282c5bf46439272190a3fac607114d1fc621c853901651fb60d288ef03e11f5e67382c28fab) (ReplayFast.packedGroup 6 0x2024403829716ee2df41d8810f16fe11cc2df81af02ca2de42df8b7116e606bc0878b7d1586030c4038107052e132c13b8bb50c6a319c000886507c609c41c98b7100fa0ce408487eb089d0e4e1c987d687130b14444838911122194355438996f2111401e8b75093629740d583b716f2233c28f821f0dfa0b644f582d1071227ca1dbcc0911860b4c40e416589ea05921d8cca716e90e4e5ba8b7f05f2319c2398b77072624c42ca85fe872716845a585fe852f2df435386a90ce5043e0878b8116e2041c03788071006202435386a916e620cc3118b7d15c60712113cc67126907165bb85e30cee2d4c3808a5b038a0b8448e888714f505961888b0e821f2df4083880714f22dd2083cb7d16e62dc435486a7021e041c5bf880710062024493822710662ddc5ba8ca70e0205945da82970726193c44c88c513022de21c9c809100601bc0838b7f021e1a9c3548b7316e2089c403892716ea20cc5bb8ca702ca0e3c35f809310fa16845718252852f20cc5bb8701071e249c14b83930c9e2264577827d16f10e4e35f8093145221f2113c2270cde1a9c0838b7f0d52249c4038b810bb2163429a8b74844f1a9c0838b7f0d52249c5ba85350726041c5bf8b750a6a1a9c3548b7316e2043c4038803101220cc5bb870102ca089c327889915de09f45bc439397422e02113c38f0b7e1afc049856e82cb1aa43538b4917c624c2087c001176a041c5bf8b7d0a6a2dd2083c3371012059435386a916e62df41c98107002a0004008847505e23174162810f0b2a167c5c08b770c7e2dd2087ca2f0a9a0ed4478810f0dce2dd2087cb77051e025c5ba8179044e14c41ee4107872605945b8827716e60cdc06181af020e15340878ad700622efc227410f866e041c1c98b7d16e22dcc35480c30f860fec21a8a9901f2112c0878337020e15341c98b7316fa1f0c06183fb16e2138c16c890516f216fc41984730d7e2ddc22b85fe821f2e043508740820f0e4c5be87cd07262df40b28b7104ee2dcc35486a7018620240d78ad70062113c087810710521f441d883b716111f463718c088f9b1f0c3e68b730d521a9c47086a105860be437e8be307c51f365c085bf08e633c23e1cb730d521a9c2d085950b3e2e045bb88e10d421d044bf439396fa1aa43538393071e2e044708c2d16e905960b28b7c8e830b0c17c858c8e172ddc700870918ed05965b98b7104ee1aa435388071002030c40481af0e1605943718b788d432dc41c8807907a22dd45bb82210c7d05965b88ce5007a2ec418f849309361a841618165186d1c2e5c085bf08e616541c7856d043e088428f8b790dc72ba413e463f8d521a9c47086e7129a30b226bc595071e0fea22bc6a90d4e201c4708b75164a1b9c6918c0b129a2eac215c38f0bb10f8e35f8af0866f030c5b8827714a6349a197c8e1065b2c94348427d8ce62ea20f3c4371531011e023813280df201c5be806f16f6079c2df86a70d5220e20f3c1e700de2dec5be842b16ee09f44fe427f88020cb464a427d865e2dfc239806f16f62df42158b77100e20045b98b71021a2dd410f8221166601cc564870b16f215044e9833683cf2dcc5b8806f16f6079c1978b7f08e6115c5be842b16ee201c400810d16ea087c110807316f21aa44d583090dc62edc19b41e780de2dec49c8b80815719bc581882680df2df403780ab16e503865ba8b250dc61f0c23140ab815625342158b770dce2dd2055cb7101c2043435481e7065e2dfc4048b8108e6087c110807301562de2092c4d7170103860f3832f16fe201c0618809049616fc12b825d17021aa44a28be3199a2dcc4708b7107a203845958d2281c30be45b88b7316fe14541fd812505f203840c1846316e904963e6847505e228bc07881d281c32dcc5bf851501c20b0c57e804d026a1fb2037cb7d00de16fc5c086a70d5223846168b7480df2df41978b7f101201bc5c084730d4e1aa45b98b71021a087c110807301562de207dc4610e8102ae56186730c0501ce27a851f15d901be5be863f08562ddc1978b7f100e200440486a70d5201bc4708b75164a24c465186e30f8501be354858d16aa02ac0c08b7702ee14542398bb50d52163435388e100e601bc03980ab03022ddc0bb817d176a0004354858d0d4e23845b98b71018611140df8b7509220b0c5ae8c9b07f601f4510406f96f2302c5ae80fd16e62dc435486a701860f8c61d84b3071e0fec5d584e30a9a23cc0e98047006e01bc13f827d0266049407d47c38f861a3231fc63f16f91bce0708a2f02ee074a31fc6a70d5223846168b7488570cbc403880110120a342158217042608545ba8b810d4e1aa43798b7116e61aa43538b7517022dfc5be88e1164a30b42a3869117aa2f8c66683fb19461b8c04b8a190fa21a3431f8afc8de72dec19a87a08c7f18fc271442b96fa0cbc5bf842b100e20245ba86a717021aa44708b73164a30b42a38be319461f444c6442b818616fc4758b70865f030c19785bf0856085c4758b7089af11cc2df832b065a1afc181442b96ee0cbc2df88090d4e1aa45b98b71021a087c11084d70a3e2de4311842b16f9135e1978b730b7e2dc45ba8809192a10040008bb50bce2df2197cb7516fa1a9c5c086a90a8a1e845bd880716e209dc5b9880110122c946168b290a8e26d42c689b916ee328c37184d70de6))))) (q (q (q (ReplayFast.packedGroup 6 0xfc6237863081232dcc02a8090870f2df45618cc4856719dc4c389fe838f2bbc46e404396ea010c5be86a70d52151429a8be30d45058621b89aa80872dc439c8bb5038e2c1457880c3117e2bac0b0804316f10586585898116f9010e1698001168e2d245bb8b73012e1684021890f16f9010e5bd838f106211141f88aef01de210c01e89490cc20b0c4f9804302c21532144cb7716e6025c14780a51791071e39c8bb515d6071c1c789e116f5071e5b984590e72117c5758b0b117e106c07c8955176a11842298b0515e22d245bb8b03111616fc5a48b0d160231642d084850af22bbc2f681c711aa2de40778b1916f20acc1698b77012e15f42bd85f505122e2c1c3803d0f6117d65ba82251486312c04285f5102618a45084b1996f6243c5be4b039606016c5bd890f16f92c0e5b9845916161ce45da800115e22c0c1614b058e722d245bb8af1176a000447d8c5916162bac45f8b0509ee2942582c2d3160a26045be4b0590862dec4878b7c96072ed406180f908be22fc575888b15de25542f688ff11aa18dc0d98b7895e31ce435386a91369215e42b85fa8e732df439c853116e928362e9863d12111cf62df873c874b24e41d2468396661a0a46dc2d310e211b21becb7b071e0df2431c2d109ea236a424ccf11701201e3c1880d100d0a965068849054a218a27ec4fd0b51071e0e388fe8b1f22bc2c746998cce1f944ca869895af2dd43338d4a9593370c6e2801d0efe1772096cbdb167d02364d1804480bb22bc4a689808087010c02e812c80ef2dcc0468077174921166408ccd17010b1e59f82c7175a211255ac45f10412abe19f878f10f12a5618c85bd09d52a2e29584cc9503060c38085939962164a3d0cb810f4231645d94a7b96fe32dc5824a698b862f123b8c771183a2cc236bcb8112661b5a531c8c31a5d05fe5bb859702fd014e5bd8a63055100c633282c30e9600c40294a6385a6194a050c0a116f9296e0d7861294b31afc2df88368dbf0fcc3dd80990b421b7a3a3cdb10e8e275a3eac81919f509ce5bb8649105e1f52015c28704e5009e013802b039d294e3378b250ae91bde64986f694a31ccc5718ab89497005c0088b8108f6131a26ac8cf1542135433f4a49908212ca44fc72f1aa922766558b7c903b1ccc67445d1911e207227dca0b0d4509e613c85b109f61742385c38f05861afc1e8463b913a227c5d68eda8c4329245a644158b2a18ea1b1cb731b3e34b419983150e160d8c0fd84150c410d8e6968333062a1c2c5b88af906c522f65bf8b53117a1b72410c2c3093e20822d2c45f012e0bb42d246af8f1e1aba51ec2cd181103ce07983dc945f16541ce8a5894530ed451749ff916227fa510c88316f52866271824d0c830bac32046ff95c61ccc37f486196fa21b45408656876f38b41db886093f3038c07683f493af36e466549c585a223ba20ec3b70839195e32b8b7c938711fc5578ab908e62e1a385cb751bd6113410b870a814b02945bb49b996f22dc401e844514ba1c0a4daccbf0c460f924d5c31d0e4d1c76415871c90872de418f88428c3f2dec30f89d7173925fe592859f16fe282c3d6471b943e1c6a11bc23716f9161603685848f971d943e58766924f2dec497861e801f2dfc292800e920b2ba44618ab091132ba458c48879c1e3892441cb810b2a0e3c2b8481f917208ba0f8cac303e11b9637a86e490172dc405f8b7290133b3c3708d58896f2e0410b84b68f03370c6e2877d0f022e32403c81f1015065e666838f032d07de3308448807707dc01d8674900723344cc4801859a25923fecb490d251fe60478aa886bf2b8c1af47f7917218aa2f8cac50be1129645c84a48fd72df459189f88fbf2b0c6aa4495892a2e023edcb81099e15b45bb87010fed1f465c085950bfd1f365c084cf17e217fa3e1c2ed12191eb62d0859b0f2d1e8e5f381ca8a572dc405f8b7283e323a4550852b16f1012e02581f703e11d063768c190f462a840e546fd954213d455a41c7838e242236ec2e113be19dc3ef452b97ca1b7225bcb810b2e17fa113c2c50c6a089a1b8c52b096d0d261b883488dbb2a8447483428d572b6c55d8ab48d43230c4a046578f46306c3d6464f938a31344e1434b86ee0d2a2f3c7390bcd0d2e168834a865b0cb45c0460f95c2183a25fc8c317310f2e5bd854d079512e658f8b3b0cb90f963998ae3155905962398164849b0f9425c84bf177508fe11f824c8c5328f45be461781fa0bcc69e43cd96f601fc1e6403785b223bc01b8344849b093434646019516073a2f1ca4b16fd08f61698b7d123a282c3fe4239812a08f411c434985a20d2201acb79006a294438181ce8bb3008454c456f96fe144c23986dc8a370e3c2a683f6892b165430041b383660c7c54a42058fb6081436f44578c2e220a225cb81141630b211cc7090ff22ddc001823905b110d65be8a09185110ce14d829514610f8e064803300a5055e46588cd0cad05560ab81550a42146a1d4c3a916fd0ede10b8b751bd612521d8c1ad19b50cb6509832c87272dc409a89048713068459c433993d60cde4978432865f0a6c4158268821f2ddc2d085950c522cda083c6a9021e041c40386a716fa2dd41978b80852f2384616410f821e2dc44198b72821f1aa43538b7d16ee0a5c0878b7f020e0cdc40380c310122dc413b83b10712) (q (ReplayFast.packedGroup 6 0x2ddc0ad8ae1118603bc01e84390bce243c5b989e10c4e0b141b684590132281a0adcae1118603bc01e890f0b9e2ccc50488470c1e056c0d3866306da1b1c5b986ad013203040f98a2e849f06dc2f38ae11412267410c8b710c6e173c46188fd056a243c5b980ef007a2ed406f80f911f227944f88331085a056c1278247100e06940df8c370bf202241d4840700c6355a203c40700e50cc6331836d06621f143e087e10aed09f61c7854d0be506de4ce81b7042e2dda0dbc7cf16f21d4c13e81b70d4e1b8a13ec75316e61f3c5bc88b9158617d45bd8b7f133a2dc431b824f0eba1d7c31988890c0602f413e8a1504b623dc4f5888d13ce24d41ca80b30b1d23de5b984d7026604d427188f582ee21fa3e7cb7316e22dfc4ce89ef037e13d42398aed062e1afa2fac5f5056b2de445c8ac30636067443889d30f9e23dc47a8929142e28545da82b492532de43a987de8347068c01648fd90222b0449445f596fe17d442389ee8beb2dfc47e89ef09ea17d24f7c753111123f65b98b7111fa06fc18b840091fb230c3508a17142a2ed406f88fd0ea632d2069c0d317092786599878301ea05644ef82e10cce0cc24d5c1bf03ed26765b8810d16e5211e28a8473108d261e57084a49303274c493496196ee1e0c33b87e50c3924d66338960911b1a9c446492d952624b22ffc47f142617fa305cb3310e2268c4e9892f0c16240c56a40b3864a02ca15ccc3505722842423c1a5126904ae0958b72856b0c244234235846a0ad24b0cb69058925561638f14917f36e445f49498fce19224a3c2170a5623aa49ec05b0fad08fe11f821105c124ce3c88a7892632cfc42c466f96f624cc337435d964a0d7235dc0290d75242e7618813121521e65be8b3312760c24339896085bf2e042ca8473104d05c616f817102cd20ee3748c348f3f2e04505879e8f47147c27540ed941e328a071c0e301da0a4a198cb7516660cc43dc87a30f6d081e1038b788ffb11fc39b84e715591ece49c8b1c8d770e9c5a188788a4f24bc293466f8f662dea14bc297170117a65708a368b1703e46ae44a78b1615ec2b843f38b8e37b440c43ed9d861ff2149c3ed17e20fca148ca1916fd063e3378b33164a28820bfc9e70db905b61108b9482533b1435d404396e60a4c2f48b770b2e0a3c10b883b012e00040bf8c9905220894253893111162bbc47f81290b7e05b40c78459008611c2498c0f913d60ab449e8b7a852720ec5be8b4916ea1e24149816d031a24c249ec86716f920ee0b6818d031e20ea2f4cb731116289c57785e916ee20cc5b845e9969217a248cc93d127215b2257cb7f0f5e2fec25746d582fa0e461c886d486930d245bc441b88362dc220ec91917010c1e57c8307117e107408649439f8e2a3c7e4493589ea2a520f0c1e119051d1e35987471b3d0c566d8831492170e9c43c8901975a3b5a1d5c31305850cee5b98097067508ee5b9804f075508ae0478591047608aa46ec281101e099a017c1c3005d235610c82170ab62dd23ecc939108a125230ec7d90eae1872396c6eb16f90cd63968d24826f0cd44a0404796e604dc02346b38d66332c2d18bd10d5d1ab65fb86ac8f470a043d1468b8ada2df423f868a917f07ec665440983f628aa1a5cb79088a0d2a177c47505de2bfa201c3c9015230da08fc8ef023e23bc201840903f1115e22b8b78893316541798498916b274c30544b7970216fc25b48a581f227ac20a489f90e2274c3e7488d93d6251c4e0488793d6163a43fc5150fd918e65bf81810b31010e0218638889b230c56e43338666332c2d18bd108410c563188db90b461d1c6cf8420816f21fc18a40a18d6a0cfc44985c70899004600882d3014202dc329866f11e10c1e318830690f33bcc48048599de6242a41acef3114920c6778890a8c772e6c31d481397363b72302c6050c751ff63028edc87ab0f546fc47f987aa37ea005c3d500150cfe19f8dfa8d6b0cfc00546958d2a1ad23c7c6951bed1ace3c786b28dbf1e3c43c433386661aca31fc99d0dbd00de0d0803683db18fc5c04155945a227a0a8c15102a9038661880e0826307b4098414f97d2053a203c661080d1a0e3418b7a87170c945344261927209820b0c38b02c11f564468b808f8725143fc479f93de2e023b0c85916e117c650985f081f70a6407d4739965e2b321f1c21916cd0c4e18983e2821f166c08743d187220f4234cc945155119ee33d8b80888719dc34c4279888609e234bc7870d2d1b6645a89431269145e2de85168d47282c594412b88b204aa18ac89306290756036805910c60752314c27714b515165578e2d0a8a37ec1b28cfb1bd62062226ccfb06c90c563ea83648513117c144411b9b3e0d5419f8333062a151468d8695089a18a408d44ab8e662222088c111067e1e3c43c4111801637ac6fc889311362064696833310f2044468d84aa8c630ccc43c46299bf637dc5c845f588e62bb22e3cb771c021c244434579826a01fc0804567901e1e0c38e856517c61e7c5a48bb50086289c3bd4545801637ec44944ab96e634b457c8306871b0e343e14407970211fc65b8b7f0ffa2df2101ca1f193907fe65f8ab883fb080c0fe81ff080d11be3d6859f1069119657a85150ec1118625586d90f61114e570862a883709dc0f243f18b8e0fc21b8c56716f10a7e14f846506e1) (ReplayFast.packedGroup 6 0x1340df83c9058623cc06b83ee809b003c5bf803916fa112c4a78b7900ba261a023cb7f00722ddc0d38b7c80732dc40078001080e15a42df810d16e500de5be891d10761502007c40700022e04241848517fa06ec5b982951932003c099895716e1003e5bf8b79103a2df2000c00f16fa00045098ac511863342007c037080e2e040078595007201840238b7b0f062e040078b7116fa0004375880f006e101c461804d09ea2bb45b98317063e1002030cb77051a133c0c087fb042e0f9c112404d96f22b445db815a808f00dc5b88b81071e00e460a8407009900e600085cf16f9003e0008b7f0b9e2df2000c03716fa101c0dd806f00022dfc28a818f001e1e4401c8a131186348c5b8827716d60f2401e8c1500761f240368a7f02fa075c03080728073003c5bc8d3916f9003e203800116fe145401b81bb1702003c27a84eb062e0c7c35f8b73021a2dc2007cb81080e2dcc007883316e1003e6cf83550d6a34b4199833f11262de45c08001080e2dcc370803716fe230c14a8b7d15863ae48038f9b0b8e226c0078b8116e62dfc14a85950a2a04941ce80d908b201dc5b88047192a047c42481770bc5003e7a58b711a363054007810d060e011c76783630c0a00a476184891012079c06088c7195a00e41c7804d96e62e045bf829516e223dc026859505be01c45b8827716e60a545bf8b810b2a145447b804d0de62122038c8491452346201ccb7916f622d47908f0b1e2a3ca45bd8fb30bba10442f94001806e101c461806f16fa06ec5b980390f222c94505807100ea2dc405f88eb04ee20cc5b58c37037e08541098a4708961e845f3851f0002253c5bd8427059e259203acb7d16e6101c5bc8b711066112c02e894f130d01c601c879116e600dc5be840703762ddc0d3864316922dec0cb807109ea2dc413b810d0aa6093a038cb7d103a2de201ccb8116e60a5401b840703762dc405f8277021a087c110807109ea100c1e481bf0a3e1afc24f803909d501c65be881d16f100e60f182e3182d00de5be84070b7e2e045928791006e11bc0788b7904c609741258b7300e2203c375803900e22df420385bf02c500e64c68d53014a2dfc0c187b50f42112c235808116f633344a78be3118a2dc424981eb007101c65b98b7d080e16fc5c08b250f2200dc23780f116f2098c12e824b09ea04cc038898d1aa62dfc0bd87a116f62dc401e849c80e303c45bc824b080e00ec01b8b73012e2df42df8b81164a1e44237826304ba02245bf87fb0e2e2bcc17580af05b201d403886ca806f2ddc5be8037080e16fc0b14037880e16fc5be8b7703662ddc20385bf16fa00dc2d088e6836733245bd403796ee101c0788b7909ea092c5be808916fe145413181bb006e03c45bc840703762dc40ed83c8806f03a45b88403007a297401b4133809a06ca078c40700de170c5be85bf17020e44099829f16f622bc5bf859f0a2a098c2d985bb04ba095c12581bb16e201e40784163901e2e043c881ed0e3904ce20385c316fa16fc5c088af16e22ddc3c8806f03e60e445bf851504c616cc2dd825d04ae092c0dd8b7307a203c42d088e681e32dcc5bf813301e205dc0b182f10b32093457e4133808e2dcc5bf8291026601340f481eb05b10e4620385bf17022df4225894d129e261a1b7c17b072107ae5b981eb0b161d8214fc79112721f544168a1d15f507a61fd86d501d1074675c8b791d9e1b840f4411f85b20bac52440898b7e069a007cb8116f206945be8ac308e6165402a84cb08be0a7c24c808908be01545be82f316f211cc2ca851513a621c41b788c902fa003c25a8a090c0102265bd87d1071e03fc26b835105be310c08f857b07f20ed42aa817d0112074443f4601950a195a279c91512261ae4683428b96f22df449f8b7b10e22ccc4e98ac30ce621e404641d183a20a2c32d40ff89e603fa2fcc51d034a24f40bd8b208beb29145bc45f399162c6a2c7c05b088a147c40082c28b17111c12a40c19e4203022bbc0f908aa037a248ca150c8911f622a830f1a41030642d80c11e59079e79088ab114e3cb43068f0b12150306418890110b10086010801f00322dc406081e688c718544a18b8c885b11f40b1442b8e662ba465a440796fa1ccc44444059d9e00a410d43a9811e0ffc2f940f791be03da1b6c8c3139d0cc6399822c856b2114215412d9d8a3b5c096425b88b61012127cb7b007a18020f0c023004207820cdc19903361c5210ecb7f1702197423c85a101d1086e1d3845b121507de0768b810eb21d4c31984630b1a19ea0f9cb8116f624fc49c8b5b107106de5c087910659068e07681a2834f2e045a4879e83472e045bb867b129a253c646415b913e2de2095cb7b1e1a183451f40ef93b21ce2076c0ed16f220740db40ed933a2dc40768b73034606dc077822103ed03be50486a081db06dc076881d16f103b65b98b7101da2dec22281b715c2230c077803d133a056c10d821d0c6e04ac0df86610a3e23ec248890d059a316c07e8965122a162c484412b836e282435040ed836e2dc44ce815b0c6e04ac48788c3043218dc6ae80f901be33f45da875901d9056e0db824f133a096c5b88b73036e267401e8ae1118603bc0ad81a7037e20740f98b7a849f20745bc41f3843e091c24e41a794121a820adcb77049e06dc4ce8b71056a2dcc06086370432))) (q (q (ReplayFast.packedGroup 6 0x1c944cc41fb8f32225a0fcc2190f121b220fbc0bf16e501f65b98d2d15f201f20f9c2d316fa1bac59284c082ef2dfc0bb84c50b3107ae241848503d504ce5598fdb026507b64458d5e83d7199436041e98cbe1ee20a5c92f0295079e4ef81e389261eda0edcfdb10d5075e7e986bc837f2df450a887a82831af40a041bb9f3629820a0c0d7028106ce21c8b85085d069600089e916e5068e4ea88170f35065e173884882fb05f418541838e4222220bec413082e2e2a0b2c82f068d00060008b7c82c7007c2ec415383f6275a0a8c0cb0861050606583e8826703647e983e910d6032a078cfa501e1047e76788a108b61812086cf3f090103fe6dc85a281fb214c7e840f5988a235a078cc451f8103b67978f4481c33cb4455400b8016225206cd00710e5035e80388768197401c43a401586820f541aa8db90d5e168c6fa8b9119f61ac41d38f2d1e8632b46228fbf1c1606e47618ed7167e3c547948f3f16ca3e947dd8fd50d7a17ec00588931136181430388a7118e236418083df0bd640c2008c015002103064968b7c8177174416240b38f120d72052c38f094d027e0a98150812316bc07f402f865200ba045c22b16ed02261778b7e80fb01c434a4077861a0e3203ac00d062501ce35d840480e31acc3c7406f828208d2030c2cd03e100e64d18ad4801f181c45440018956003c01c80010b7a06da01bc913006d0156470889c80732dcc00081b70002003c0388073007211cc0fb8b7f08fe27ac02a807511622b0c305405591222b842d540398002003c01c807301da01bc03882a515c224fc252403980c201cc038800f11b62ccc01c800116fe14540c085971586158436d80e901fa258c0fb81810a2a236c14e88b113d601dc02a8ae90a5e274c3f682fb135101de2d58907154613cc34e406180e6003c000806100ea2dfc0fb88b115c222444f588fe80e7003c0008b7900c201d45bf81f711222b844f588c311fd01c601c800f02c22dea037c395016622bc4f5889115c223fa030c001108e06da01cc00f000200e42de81b680732dcc01c800f00e200045bb807300ee00e403881a500022ddc039816516f211cc0078325159e13dc03788db1162018203bcb7f16a6258403a8b7913a622c42fa40758196112424287f080e300045bb803900e601c45b9407397022d2c36b4071800201c40768073112222c457089eb11fd01ce007851716f101c6007803916fe01c446d884716f222c4561806196f22ccc5bb8783000224bc4e986c701de142c4c0815b008a1aa4488868f04e61bc40304071801e01cc457807080e700e45bf8001001e2ddc46d884716f22b0c5bc843716661e0c49789d302b6240c52f80f50a8101c628b8b7880df0c945a6871880732dcc01c8b7700021c640078b7b072a10dc393403996ee000438c800f065609fa007c00f00722b0c3998904809b2ddc3c189488073003c40e804d00e601345b9829d007201545bf81810a2a00045c08791164a251410e887f0116117c6ab404d8e66013435386a916ee20ac3c1800f01de000456188b9017a19cc6548c671a02248c55c875b15ce1924246806f0fcd013601c8b7300aa132c5bf800116ee1c64239800f04ee14ac14a88b9009a01c43278323072e0e6c22382cb0ec223d454c40398002003c03a86a90d4e22bc01c86e280eb003c4578001073e2e04039800f000222bc1cf8b8113d61d245bb81ab0f0620ac2df81a3089a136c17240738b7e251a038c8b915862ddc3c180ef00022dec49f8b3310e224bc19b854b0bca35244f189ed12d625b44b786a90f3a187433984ad137a1f9c55c82bf149901be4e889ca80c3319c45b82c4808f2d044d2400f801e12aa011c0230695003e000800f036d00e639887530eaa16b2007c5bf16f2003c5bf8b73037e11cc27a8aed062e0132007cb7900720c4400081a5007a13d45b9804716ee179c037806116f61b1c007406f800224cc5c08039008e2ddc2f38b7300de2de40df831118120b34026406f96f61b1c65f877306610186407828116f21114536807f12a501362df8400808f00e45b9800112662e0402385b50b5e01345bd853500c233dc000406184021dca026c29d00aa2de40df803d062214742228c090692081c2c782cd06ea0dcc0bd85f90fda07e403f84190961011e0008b7312662e045bc80391356016c5bd80bb05ee024407c8535197e1dcc06f4039800224cc5c08b79007216fc0008933170211cc27a89eb15da07dc29f4039800215745bc803916f600044998b8116ee2dcc0df870f0b1d00e6000890f0a6a16a2007c8c50ee60e02000cb710002101c0078b7d00721bac4078b7308e62e043c88b2508fe156c2a3847916f6253c4a68723008e101c000800f08e62e043c88479129a253c23f8b7d00721bac03783b90c221d5c4c8404796f206fc65b807916ee1a3407087bf176a0ee201cc4070002003c23b847516e632642398b810f222df4592847f0376156c691847916f633341fd8b7104ee00e42038001001e11cc5c08d3916f900e65bc8445037e00f42018cb709c601f4080400f801e00e45bd8b270f222dfc000847f080e06ec49c87a10e7a309c24284830ad22ddc1468b710cca09dc138403980722df42e78b7e80732dc40238079051a003c01c84070f222dfc000847f03762dcc04b8b7d164a069c4bf82b5013e) (ReplayFast.packedGroup 6 0x165445284150a9a117c5d588fe84af2dec599888482833ecc7d38fbb1faa1c340a040118442087c16180110ae5093e24a868a849716fc24a423d88e6089211dcae906b2137a11ac4b9170105f6168817c84571f4c3ee41f197022d2c3c481f081e70bac0794225862224820b2c9f702c908766f5855e842b128c25087ba81ab03545b94201817a295a031c0630559026e194809b0e9507ee790860d140907e614d8287020618fa04dc09b14f507de509881e83eb2ddc4158b7f14121ccc0d0412b9e4204aa0f8cb810ef6315432e41e780e2382a0eec72f0a61072e5c08789164a02f44cc41bd97022c9435141a599161e9409a41a196fe2b8c1294039839200e20c0cb770cee1f941cc417b96a61c0441586dc81bb3c8430680dc829b22c422940db8352036a0a4cce90e6a295a09fcb730e3e337c143813f06d504d64268b82825b18341de4101921e071a06ac0d5047502b604a812881171ccc55e8adb081d0226458842a80ff04b478a407595d21c843b8406f95d2284c4618069958a176a01dcecf04b60f6201bc62d037900c636f874680472e044a6882c8027282c10a4001800206945c0893903cd00060d28b8116fa284c592800100260a3413b8b7b006e008c047806f00622dfc034803b0d3216842ce8591165a07742d984e900962de401e8c90807706945c08b7d14262c94009828d006e00ec011803116fe2ca40478b7b04ee068420e871304322d5c2d0822501920dbc1d44069834a2e045be8a13011206945c08b7d14262c940098001051a00dc011803116fe2ca40fb8b7b00fe007c00c83ff00f209dc03a84450b4e0eac523817b03ba01a404585a10b3a1c4c66683cb0292160c2e285330b9502265bc88b9045d00c60478b810b3e07e43e1841c8047004c5bd8079006e09dc0d28b81004600c40258b79155600f422284f5062207cc1a1404b95c62e045be8a13164a2b0c67481550e6a16344cc879919fe1dd44328b8116fa31ac5928a550e2500c6011801316f601e401b81a517022df45098b2500622de403a8445009623344658cff10060be416182cd03e2288a025c03700622de40d28b8116f611145be80231426012c5c08b7d142607ec6128201158a2774340872b031a25345278542809719fc55081f1138a0e22018cb7d034a2e0450988b9045d008e0098b7b00f200dc5bf83d70302167c01180890061008e0d0803700262dfc0c0828d0a4a012c5be859f05e61ebc2618b7b034a2e045098b2504ee008c5be81a51702284c45c822e80472de401e84450e820b4c0f887a70d022f9c05681cb05b21354011403b834a2e045be8a13164a09dc0d0869116ae02fc5b9403796f606945c08b7d14262c94009800104ee068401d82fb1186079c666894f129a01e404783ff02022b8411a8135029a00dc5bc803d088a30dc10e8be7047a2494103851f09d2084c0ee414d834a2e040f38ccd03ea230c5be8a13164a004c13b81a111461eb45ab80bf16e504d65be81a51702284c0fa864682032dec01d81f703ea0ffc009808f034a2e040f38ccd00fe000413b828d00de007c00c8b7d14262c940d08b7f105204040d28b8103ce25344a788c316fa284c5618d3082032de401e8445079608741698741020202fc5b941018c26040409a85b309b216ec0a184e1097618e209ac613020205240a681350286171423384690b9907de5bd807f034a2e045be8a13164a0004009828d04ee06844c58b97086e1a4420e8797199a168404783ff043a0fbc05a8b09148d00ee5bd81a517022df45098013000209dc0d088c303ce253c4a681f716f200f4222822b15c2092c27a82350076218c4a9884309d20c5c500424b96fa06945c08a1303ea191a11acac512b108ae5bd81f716f2111401e81a51702079c4a6894f11862df4509801303422dfc0c0859f045613d428a846111de0f245628d30845706945c081f516fa284c32341f7834a2e040f3894d129e230c5be8a13158634c20f3c1a517022df450982770342079c20e41f5834a2e045be8a13164a09dc0d0869103cf35945ab406f83ea01ba0bbc3d50b8d00c623b803080272ddc00981a517022d2450f869316f9004e5be81a516ee33245bb81a517021e244618b7d142610744a7894d03ee06945c08b7d14262ddc3c4841d199a2dec0bb823504ee068401e844503ce08ac1e4896511e6004c1e187c9017e2dca115c1a517022ddc5be80b3020907de5bc8ac31a61079e0d28b8116fa284c5bb8789083a25344a788c3158634c20bbc1a516ee05dc1158b7c82ef230c0d28b8116ee1e240008b7d040205dc2708b1516e505de5be8ac5034a2e045bb88e7167a2d1411a8b7b0f12230c10086eb164a19441698c09060a284c20e894d129e1b143ef8ad9173e1e9c0f381f716fa2b140d28b8114262c9437587a70f12230c5bf852902ee348c15c868d04961fa405c8b7283ef20543a2854913a2186a0f3c1a51702284c5bd87891186080420e8b7f199a2b142948b251a460004222821d03ce138458a8b7283cf00f40d28b810dd62c943c4827702ee07dc0f3824b96fe06440018c330c820b6211ac1a517022ddc3c48b7d065a08d42748104840308045c0423580022c545b9422b970224e44fe42019426080210ecb7b00fe0ffc1e74215964e1e245a487b283f72e040fd820193ba1cac5c08b2513ba)) (q (ReplayFast.packedGroup 6 0x16fc7cd8deb07aa171c67d86b10522231c696833f14d624c40fd8cad1566236413b80631bd61c247a580750091018e6cf804916f2244c0ad81c8809318347908eb91a360e6c37b85dd012a0a941b8843104c60c32011c2190f122e041c7824a80072de40248733000633a45be400380922de40018b7d16fe14ac5bb87830e6622e405e8c11196a124408c8b8115ea2ed41c785950cf207bc1408b7303a6310a001cb7d16fe0bcc024852b16ee1e0c3998b79117202f4077802316f22b0c5bf82f3071e1654239818f16e60c9c509800280472e0447380230cf6284c59285a106261b9c6668d0105ce201c13b85e113a22dcc12a8c4300c6343c0e9404996fa2dcc5bc88b916ee2b0c05e804903ee1e245098b250292185c15a8b7f1a46000c011815d1a6101265bc8b7308be02fc5bb8b81071e01245c0838f16e6117c05f8eb9000236c45bb87091c02002c716891f16f222e43068f211e960bcc1a88595013e1eec7cd83f9064e08bc08c8a090ae23ecc2be83bb1bd63c341ea85c719f618143fa88c71a5a04fc18a88d3138e03640dc843112160b7a024cb7f15c61c0467487f70e6e16fc41b809109962a1c10c821f044207ac36082990e960bb427781f880072dfc1fd851308be02fc5bb856f08e619e442084e30006012430485d70fca0302193cb810b2a0e3c17987bb093216fc23988270ada0ed410f83270fad052605e8148870334b418a8db1136e0dd2031c47f196e348c03183d086eb079c583885e847b2de43708deb047a0dc404a8d1b0ded0dce08481130e090dbe0008db102ed0dae5c082170c52032443e4369970220cc5b94267865e099a1afcac304ee282433e81c486bb2e045bb834b1015082e5bc8ac3117209dc59989d3125e0d5c3c58a5f12d211fc105435796f22b0c45c8b3306ad0d6675c82cf012a1abc51541c596ee00045718a090e021b645a98b73017e09b4199832f04320712105c88307822892102c001066227ea0e4cfb31e1a3c8475c8b791e9636c476786e114d6280c7948c8b14c2050406b812b07d20dc40658095055a3f3c56486af1455065e17082051a19040629a8100821f2de44578b7b10e2274c5998b77008a07240ad884514ee1a3c1d686670d06082c08787bb108a2ddc2fe81170df62dfc184847305e2065a1abcb7913a621c401c433f862a0cfa0f4c2e113be07a21a5c277035e20dc19789e6868f274c29342bb96f22dec49f817513a621c415d434185c221b4153876d15260af42b785ec867f0edc41b42739666274c43886d082ef38b467d8deb02ed066e498819b04e50cce39b84fe85632dcc5bb8b530e0219dc0c08cc1056108165bb87e5150206bc13b8837065e0864110821f0bfa08143a580990b422dcc4568ab4864b29f414d832486633434197426793ce099a195cf210c1a260a194cb7316ee1f9433b818106ae2dba192c77716e507060e181c10e150c8e05f8b7283e32e044a281f084272de41098a470a3e28f20efcb811272077a146ca830dc905765c0815d0f3226620ffcae30e422e042b28b25158a2ee40ff8799100507767678029051901765c0805d1702287c59281dd06272e0467f8998861b3ca40658c8b14e6075a029cb7b09a62dec275891900a5071e4a781c682a7054c3fc42bf857e1fe2101c60d1e4229ac039820281b7036c2b1430b9e4218341468379052105ce656817285f727b42e441738d3605ca05dca0916a63274639867f0176223c51c835e81ab0a3c06a42e39f361834790829105c502de7cd860d1e42206405b8cfb05f50a36767828d0522116c53542c59d9e268416242e3918e24c417143079e52043406e82e485bf0b7c06542fb8fea101446382e383f60bea101c1fb14060b8a100c20304010c16786821a85cb03d407882e482673ec40994301940a0bbe4698cad05dd0bee65682f996fa3e6c32680f505df2acc172c0d9053e032c21842e3995a3ca434d8c8b02e50b7e14f81fb188d0b3e094895482ff085c5bb8b530e02086414d843302fd01fe767807e859727c420f423994121b3c335881b06b104ce5be8f9b0c9a04ca0f0cb3316f9066e0f0819b04710b1e3588a6b02a10b16498845b04e506ee11e845b04c505464988a03037604b40a8421b852a086c0dd88c711a603641f480cb053e2acc656812d1406116c4aa427f8c1a09fa0edcfcf055906ee306800e8267234c0994151918e32b40a841738ffe236406c8431019606ec0ed401b81c2231c794817301da006c00f8cad19be054655980f5054a0a7c0a841739e5203b46568ab311b2036421880cb053e076c533817314c10b0e1c782de826304c41f88ec506d1054e36f815300610afe18a8631117d035e7ea80d685733f5418041db9faa076a156cfd50d790a967e980d6853f3f4c0ed429d9f4a215214acec5102503667ed80d881c3181c07042918912229a146c835114d09fe41a88a880e301c45c84273858e2162131c2c71e2d08f659f8f16807f00fc5b8416982d200ea0bdc78302f508ae5c4822a83d72ff40f5409f8b6e027a119c5bf0479058e41584bc803300640b1423188121bda0d1cac7034502960528b80816f33ec05b811e813f0a6404f400995ce00220bcc4730b2a0e3c5d88848815f2dfc2cb845f05e6025c1fb851b07f20ff40bc8231046602bc29087ae84bb3714254874d04b7) (ReplayFast.packedGroup 6 0x8d402688b90d521a9c09b404d8e92193c4ec89bf0a7501260018b7900322dcc5be81f7106602cc5bb401f803e2de400c81f716f9007e00f8b73000609dc14781af017e09bc10c8833065a2df200fcb770032000c0598b7c80332de400f8019015e2df200cc01906d1007e00f801916fe00542558b7c8033000c00c801f16f22ddc5a987830d3e1c0417d8625105606ac5be86d901de14d43988635044e2ed4116864f06c21eac3d489d102f601344368acb046d006600f8b7d0956000c5bb80010012007c3998107100e2de45be80ef1172193c4e88463088e1e0c415895b1b3e3e6c75c8db10e1238040058d1b02a600c41f9889b0a562dcc6968af90032079c09d8605008e20fc2bf8af916f222e4083864f13a63c345c080910b7e1ccc56189c304ee346c7d98b7f0a563ae47a58db107da242c04d827f118e234c1c787d10b2a087c110821d059e04b46568ab3054a10c406581d71f9e298409a83710a26132c179809f0092155204dc1291bd6157a023cb770a1e011c3c0401f96f22df400f8b81015e16fc04d8217017333a44b980bf16e502be57187f68137000c00f8b7d17022de42df835e80bb2824602401f96fa2e045bf880b003e0054444873704ee15444ed401f96f2000c00f80891e1a22bc3708ecf0002202c7d98f9b16fa38b475c8f4b1b622ddc70087090016247c450827700ba299468d8b730062054c57c839b07e60e042ee8cfb03720b1a02ec01f16f2000c0448f0d000236c440581af170216fc0bb81d11d9e3ae4358883716ee0d2c5bf84730dc238b43848e010016247c4508f9b1e9634b419f8a6b04fe231c5bb8277065e2dfc5be818f16e62be46968deb043209dc5bb87091c02000c4f58b79115e1b847678fb31f362df45c08eb91e9600046d88a6506722ba400489ff1e1a346c1cd8199134a280c4db82310bba2d044be8989025a025446989cb116e123c656837113a227641ed8ab30f0207a46cf805c811327ac45789d3125e272a02ec6e11e962dcc6968af9109e06940a0860d10a20ce47868618803f202c00f8b7916fe00545be881f1702085c2cb85ff0b622dcc1478b73071e117c19d80ae803f38b40008db116f2000c00f8b7d16ee207c50a8d1b02a600c41f98cfb1d721c244db8e011a5a2dcc57c837503720fb413b880b0736002c48f860508fe22e47d98b7f1f362e047a580a51106027c2be8deb046202540948ae9196a1cdc39a85511abe0a6c1438057070a01740a88f0d10e209cc105405d8d0e337c21f801880932dfc2598571049a2b7a00fcb7f0a262e0423985bf0002202c1c785950b2615bc1618495014a19e42be821f0442026c0c28187048a2dcc22f809f049a132c0d7835b16221554024805d003e2dd45bb87e9048501765ba8b770fd20902024c65b076a0efc05c80eb05fd000e5be808916f233a439a805d16f2022445c8ae30c56000c024408980062de40608277011207dc5be40899702085c5be888901121cdc405826f051e2dca060c00316fe2de400a804916e602fc1478b7d00c72ba45618a13164a34e40aa8ba916c21cd410c8998809320cc5b94015970211cc25b400396f20054001814d16f9000e5bc80030dc23b3c75c80011b622ddc3848e010016005401887f907e6226c450827716e602fc02481f716f901267d98b7f15d22de437088b90c1a3c8475c8f4b170226cc5be8883011238b46f58cfb138e1ac40dc829104063c344e985f707820f1c01f401596f20054024881d16f901265bc8b77002a01240a48b7c80932df45c085bf16f2000c3708ecf1d7200046d88b770e1238040058e2d123e228445c801516e602fc57c80491f6218347908f4b158633a43268a0919a225cc1b181771bd60fb40ee8a6b126207ec656869b11a634b468d8fb11c0218347908eb90dee02541b882631e52322c3ff82a50862032c0eb8fcf1f362982024c01516f2012440e8b7c80932df45bc80030dc23b3c75c80011b622ddc3848e01001638b448f88a1117200545b98af90c1a3c847a58ac3037a1934504814919a20e3c2df84d71b3e37ac24a8f9b10c205dc1b189f50d6207745358d2d118e24c421081fb145632b404a80f506e2098c7948c8b01e20a9421880cb03ae3f3c14e8d1b084500565be8b7900061b847678eb9000236c45bb87091c02002c00a8d1b02a600c41f9889b11422ba43998b7315f22dfc60a882b00463ecc3068f211e9602f469c8ba9170211fc50a838f0b7e3e6c696838111062ed424a813b0e52091c1b186b11b3e077453588c7126207ec6568ab311b201244e985f707820f1c01f40499f662de43708f211e1a280c7948c8b0282298409580d706e210c410e80cb1592076a00acb7d16e602fc57c8b7900061b847678eb9000236c45bb87091c02002c716891f11422dfc0118fb315d218347908f4b0092284c0a9806f0fbe171c39a8cfb04ee072c35885bf052225cc1b18a6b1a5a24c411e81fb1e5232b4645869b0ffe23646f58ae916f2284c3ef873503962c9415a8af91f661c247cd8a611f3601bc6cf8ae916f2284c3ef8fb316fe1b8445c860d1e423ae47a58db11a360e6c12e842301fa0ab400a82b91e1a10c44e987eb10ae266c6838fc680932de45618b73017e2be400186e11d9e3ae40008db116ee1c24700800b1c5a247c4508fb3117218347908f4b1702)))) (q (q (ReplayFast.packedGroup 6 0x2df4599823316fe00f417a8be71412132413b8217004a0b4c11b8193153a065c1988a30811f09b45b9407b96ee085c2cd84cf074a18a426983a10552030c33282d3010a08dc54d80cf0aee111c42e865506a6023c114807b0525027e0018b810b7e009c04f822516fd027e3908b7d158a2824301401980062dcc05f8018805b00b45b94027801a2e040018027013e230c5748b7d0146282403440a3801a009c5c085bf000611145bf880b058605e418f803304ee30241e187c8813f09dc01e84f5035e100c1a28b73013b06bc27a803d04ee11142df80bf04da15e410f82210a3e1c0a013cb810b7e009c3148d64804f009c5bd8b810b7e02740008ae916ee000c27a803d05ea2f9c0d7834504ee2df459985bf0e022dcc50480bf04da13241978219043e088401b87a313be00943db82d30a062c5a04ec09b1aca20da04dc00309ea00f417a8be7035e0d1413b840316f62df459985bf0002086410f82210f46059c012816f02d60b4c16e8189041e0a8c376818506462dfc2df84f5035e1e8c28881210a3e16545bb803d04ee2dec5be8b3300022a1c05882a1041a023405a82c907ba1394548895e811b315c16b8123023a038a013cb810b7e009c10b84cf07420e8c5ca8c5f051e2dca013cb7d0dd62dec599800116ee230c0d1872100ea2b145c085bf064a009c191883680bb2df459986eb158a06fc03a8ae90e42068c4618219004e1dbc37a8c690ece198c51a402796fa08645378a7105c221bc153876d057a2a34544863d0bd9008e0a58b7a801b22e4001808d0046009c0068b8104662dfc2df805d042e02e45be405d835e09dc2df81c516f9003627a803d05ea06bc13b840316f611145c085bf071e0164241848503d6059c3328beb013e0034017816f0c52153c2ab80a3079a027413e4059862213d40d7803d068a2e0413c8277088a16fc275850900ee029428c8d6901622d7c0818b8b069a11442dc814300b2218a013c1af011a2dec5c085bf004e085c31480c903d61f32013cb7d0046000c27a81af007a0d1413b8403011a2dec2228b810b7e2ddc013855d08e62ba41ae880b110e01b43e3849b106e0cbc33b87e500b2086410f864909e20b64431851f069a042c0728bbc804f008c00181af04ee100c27a803d011a2dec2228b810b7e0e3c02e8483090a07ac5f588990a9e009c1e6886306f901760468b7b1702008c0d7838f000613d401e834505ea09dc20185bf000201740468b7b1702008c0d7838f000216fc00184f5007a0d1417a8277080609e45b980bf06b61ddc1368299043e08840b387a302d604842808103042a14b202ecb7f10161f440bc8bb1150e087c110831f1132246c0588ae902ce18dc013851102d6096c6754023811a2dec0118b810b7e166c1c7807906d5008e5c08003011a2dec2df802301562df45c0800300ba16fc1af405d8136120c242866500b9026e5be8ad1141221845bb828d0e4201dc04d40ab96fe11cc112409f805a1c2a04dcb770b7e000413b81af032e327c6b440918d7e05b4016405d80322dca011c00116ee02345bd805d10162e045bf847315d201d43908b7d00061cb42df87d102f2008c0c78bb10442070c18f88990c6e2df4568827712360cbc23287650e7e08fc10882a70f79017602e8b7c811b2e042df89d3011a085c31480c5019219841d280ce811b2e040458b8100061e145bf823300022dcc05f8b810b7e2ddc5be86eb16661e140d1872115d201d45be887115a21db441b8325043229bc538834105c227c41538a89151a2832045c00309ea00f417a8be7035e0d1413b840316ee2df459985bf00021e3423f8a0906462dfc41b8a870432087c11080b102ce1e8c0b580250a22141c10782a3067a08341508a250f6e277c0028a3280d72f9c68f401f817e16fc41b817f150d00663698a5880072de40018b7b003e2df449f887103ee006445d863511c22a6c44e401980d62de400f8b7d00062dec4e9893910e224fc00c8b27066a18d43178bb514362b0c046406b96ee000c00f8b7916fa07dc49f8b7b127200645ac86a916e620cc14b401f8032007c2558b7c803f2e0400f883316e5007e5bc88b916f2000c5be893f00022ddc00c882b0f062e042df8b7b0bbe2dcc00f89370e620a2c5618ae90c660924087401980062dec00c8b811272007a00cc00316f22df40358019042e000c5bd85bf00922dfc3ec801e80d722e41458ac30e6a2412026cb73017e0a245b9401980062dec00c8b811272007a00cc01916ee000c5bd804d126e24ec11d8b7c809b000c00f401980062dec00c8939003d0066001801900932de445c8b7d05161cd4674401980922dfc2ca84731f663ae471680011b622ddc3848e010016247c2df836f0c0a3c840018b7b1e1600646cf804d108a1f64055821906c6242c07088451bd62de445c8b770e1238047908b7b13a63c2c75c8f4b16fa3e6c1458871158617dc4cd88c705ce067c42486af01be0bc407c83f500d60eb41b3850f11a628ac04a82cf1e5203b46568ab3054a10c406581d71f9e29846458f370c962544141404d8006007a00cc003003101265bc800301122dea00fcb7d16f22dec4e988b91a920a2c0cf85f680332de445c8b7b13a62df422b828a800701240018b790032007c3c88945009a000c5bc8019003e251408389eb0e91013604588b90e66) (q (ReplayFast.packedGroup 6 0x6e431d844504ee02fc0738b7d0ec2337c01e844f09361abc0068b811e9611c47008231012a0a541858027003e135c76782c517863e6c4d081fb02d2231c65681bb06560b92013ce2d15f2006c6cf80011b62054c0388cfb0e1237ac3578b81017e11c47008231012a0a545be8009001a3d2c5bf8fb115c600cc05f827700122e04001873712e6154410f81130212009c369802f1042155c03b40339ade3aec094819b03f632b434d82f8805b08c4056402796fe00347d880091e960b140fd8cad0d360be200fcc650b1209dc01e849b0d85006e006818316f90026006800916fa2e045b98b77051e02fc13b85510e6e2222008cb7316ee166c10b80d5093e0132007cb7b0cd21f1c22382568013009c6cf87091c5a346c00481b91bd601f2004cb7b00221c1c7858003001a2df4599801f00b23aec0888e2d16e62be469680271b3e00046d883550d5e03fc3fc8277007a02fc0338d1b00e233ec31d890b001e2e045eb801b1f6624bc0048709118627ac11d8889139e272c3c38737088e2754137802d00da0a6c14780471c0237ac019401f96e62be400082770e1238b45c0892b1c02007c006802704ee000c01e8b7d16f62ccc0088b73017e019c0008db11b3e0d5435780ff0a8a38b43fc8b811256171c67d863b0e0e3c2c02c8ebb1216003c11d878711862dcc05f8001004e09dc5be800d11121cdc197801113d6346c5c0892b1c02006c7d98af91a5a2dec4978009000600f46cf87091c5a36c44e789cb088e27546f5802d00da011c019406796f624bc465879d10ce25d430f401b96e602fc5bd8011125e0034000800916fa2ccc001803d04ee2e04571870116a628242058333036a1bf43558ac109be32d43318697119e26bc11582b7132a006a00fc1b91a360e0200eca0915c617a4552862d1239006e4c789930d9a20943b4401180ce3ecc7cd80011b6234b415f831516e602fc57c800d16fa009c6cf835504ee1c247168b81118600445eb85b70b62222439b873504de0a3c70085c7014233ec00f8ebb0c0a346c1c081b9003500466f587091c5a000469683151702009c13b8b73125638044e381b91b620afc2e38cfb0a8a019c7d980690b2a3e6c6cf8421017e00345be80bd16f6000c01e88890e6e1cd44b982690612087c110801d0da6117c41081090cd21f1c223801080373c847858f4b1216038400d88c7059e0ebc6e18ac903fa0c0200fcac3127e325a00ec63b1e423c2c7a58ecf080a006c03f8095145600742548a3b1592308c206801e80cf00345bd806716f901ce05f828f0b4a125a01bc001017a2dfc5048c9d06121c0457180bf04ee000c461890f059622244b38a630472273c6af873715422b042f7826f16721f9c412877d051e00dc08b86f90ce22e3a034cb7f001a2dec5be80678596243c4618a0915c602f45998277111232744b38ab704761cdc1848d5f1582307c33189cf0fce0aaa00fcf4b114201cc0708a05003d01761a38b7a80b32dec497817512e20cda019cb7b0e0e3c2c7a5813114060ef40b98c8b109a0f640448eba80373c84785801b16f500be05f86d3091500b605f8277007a1f1c036813d088606c2013c00d03062df200fc8c705dd00660688496801b00645c0801f08e62dfc23f800d0006139c268802711862bbc0348b7c804f0f2468f80a9013a2dca00ccb81003e120c24286650b7e00643148b7680332e0400f8b7d16f62ccc2398b7f0906121433285bf00060004380802d1702007c2418019004d00b613b803d09ea06bc0f58beb186e0cbc1a2889904322f9c5718637090e1d8c3bf82c10ef1009e0008b81003e11cc5bf8b7d051a1c045bd8483090a199423f85bf15de01d4273805d171e237456b401f80062e04006801f004e06bc13b840309ea00f41a2809d16e5009e00f8b810b7e009c5bb82170f99009e001801f005a2dfc0138b8118ca16fc3e8809116e5009e01380010e42003400f880b1702230c574807500061cb422285bf000209dc01e84f5035e20dc1a5832f0432087c110851f0686081c166888118ae0b844ef86370a06208c39f8764805b2e0400f85bf005a085c3e6402d803e009c5c0802d16fa2824000870115c62dcc5a985bf000601d42ae8aa5123a31940e08328805b2e042df80030bd218dc44c8b7d02f2157200fc027170216fc001802d062213d40d784eb15ea00bc001823316fe1c045a983e1035e09dc2df8b73017e09b4199801f04ce0cbc5be8219032a22f2017cb7710662dca016cb810b7e00b45bb8217099e0e841d18b9518be0a3c5b9402d804e2dec4978b810b7e000c00083d3005a09dc01e84f5035e20dc1a58a8708060bd41a2821f044202c43d182a902420b4c5be8167166605ac30f820f041a148a016c00107a62dec5c085bf00ba20da013c00d170216fc0018027062201ec222838f00ee0294017800300f62e040138077005a07045b9402d8002000c013807b00b22e042df838f099e2ddc03b8b7d14122b8c3908a81005a05e435f884918be1f6c52985a1053610d40d085d5050a18cc6af402f96fe202c2c9856f05e61f440bc8595014e05b4019802f161e0d2413e82d9108213b4033845108ba09d203dc003004e0c440068b810b7e2dec04f8277007a13d40d7823308060bd42758b7f17ce01ec0d785bf04ee023c00080030b7e06bc18884f509d6) (ReplayFast.packedGroup 6 0x1c0098009000615940358504800f004c3998ae9118600ac0048013002a24e41b68b270e662dcc05f8003007a09dc3c88b7d1426335403788fd15ca180c419867515762ddc2f0882b017a201c40687e10efa2ed40838007027a003a015ccb516f9005646180130e662ba45b980bf0006002439d827716fe2dec5be84ab00de06bc083839f0056135c4cb401396fa2dcc004802d143e00c4323800300de09dc0d78403007a19d400a883316ee004c0a4809d16f500c60048277164a00b450f8015128a29e464d8d6516e608645bb8869006100b6016801500122dcc05f8b7d020a09dc018c88901661cdc3f9402d96fe005423985bf0012000c016832316fa01bc01e84f5035e18a44bd883716ee022c110821f1182147c006809a805b00542df800900062dec2228277007a13d40d78b7d142601bc68f867508062f9c5b980bf04da02742b18221043e154c1c3851f05a6017c1a64015801200b45be810500122df45098b25002a24e40188b72802b2df401981bd16ee2dec03c8003088a002450981ff035e13d401e827700962dcc05f88690af2005401a8212806700245be802d020a00245be8b25142600cc49c803116e500ce5bf8b7d005a2dec5b980330057000c13b81af080600f433a8445017e15e427a8009164a284c0008ae900561e240e586931a460ad439a863307f600dc3e5402b8006111413b803d017e15e427a800916ee00ac14780630e0500de10482d8806701bc00440318ab6234410c886916ed00b6019802d00122dcc4f58945118627041478b7d04ee00c2019cb7703e22df2018c32d14261e543cc8b9307c500b60168b7316fa0cb410c8868805b2ddc0f88b7c80572ddc1478079012e34cc28f401b839e0c440ea87c6802b0c7c18b8a4710d22dca006c277178226e41a24009801200342558b7c801b000c0068b73003600545c085bf005605e200ac0090e6600544448b7c802b230c574800900362dcc05f8003001a11145c0801516ee1e0c4158b7d017a009c13b803d09ea06bc083839b0726100c4cb8863114a135c644888d18f203dc0af402b809e226200dcb7300121ccc00d802b11122df200dc0090e6600b45bf800100122ddc4158733129618dc51887831702003400d838f00062bbc4618429017e16fc44c866116fa28242e7815903ea294468f89df0cb223a413b8be703c500b64448b7c805720cc5c0400d801a00242558b7c801b2dcc006883317010096399888916f9007e41587830e521a9c354855913690036004800d09562df2006cb7316ee2df405e800916f613f400184f5007a00245bb8783000220ac5be80bd170216fc5bd801f11862ba401382f5035e09dc2018733017e00342398595004a2e042ca803d04ee19d427a82f508e602fc0d785bf09ba0c7c18b80fb0d7e00ac2638575010a16640748127028a1c44519402589d600940168595017e00f413b821f0442059c0b782dd010e00c41d080b50592019427180828063088410f85950d7e315c16b805105d62c4a016c271149612541d1802d010a03cc5bd84e51466111c029402d82e20232013c7290d4a245a00fc0bf000200243998003007a09dc5bb8b7f001b14d4380882b0f06243c080837f176a24ec5b4895b076619d42238584801300245c0800d16ee2df44058b7304ee085c147826f0e6e222200eca09088a31d4030867c80370884049401982662dfa004c0011b62346c0a9800300122e0400d8279007a09dc6cf8b7d0e1211140068e2d1e962dcc6968af9017e1d8407380710236126c2278deb19f604f409c807d037218ec013801917ae16dc2ae824d003a31943698c75069e10b41bb8a9905a20ba40be84f90a1a07343d88085029a12ba00ece2d1b62054c0388cfb19be1abc3848b811d9e2224014873704de0a3c7008231012a2684162827f003a222446180bd0e022d4c05d818d066500767d98031025a32b434d88d301b210c4065829f1f362aca00cc0270036000c5b980091a5a2be408d8e2d1a36367c0008db102a601c467d87091bd601f40dc863b007a09dc05f844f088a039c5be876119be126c67286af001a2e047a584711c0208c404a855d003e3b3c57489a1003a3ecc00c8001001a2df400d8b73017e009c5c084710006002401e82770aba007c00e8fb30e1238b457c8deb1a3634b46cf8db10d5e380411880950236054c0388cfb00fa06e431d844501ce1d8466f844f19ca1cdc2a88113021216540198aa115a62f0401640339d9e268457488c31e963e6c10d8f0d078e220c23f8ab680331654019847f08f61bf400c8c7515a62f040898109005900ce4418f9b078e0c12018cecf0e1236c43578231012a268403f81bb1e1a00ec221850e805f2ba43428c1d03b100b6175851a803b1c045a982b10039009e00d800316e600246968af9023638b468d8d9f000236c40a9807119f61c246f5807d037218ec01e8277017e113c09c849b170209e45be800d004e2f5c2db802d09ae165444484e30e6e2f0413784f906e500b67168af90036367c0008db102a601c467d86af16fa1c24004800d1702000c7a58b7f1f6202bc75d83ed005e0de40398e01005a0b8a017cb7d001a2dfc7d880011b62054c018801b001238b47a580371e1a02da013c01b00062dcc0048d2d15f2046c7168d1b1b3e00046d8815300e233ec3848deb00fa))) (q (q (ReplayFast.packedGroup 6 0x2df2005c003019a001423e8b78801300140018b79061e10e45454007800603340028b79061e10e42664005800600341ce8003019a00040038733001a2ba45b98459000a002417e800b16ee1e0c415800f133d0026003800909562df2007c5a10061002e04b859b051e2f22004c00700062dcc13b800d001614dc0078459002600640158b7710561e0c5be8ac3001100660668af7024a2dfc40e8b7c8027001c0078d3916f9003e003800316e611640068b79134e0c642558b7c8017001c0d784ab16f900160038b73001a00140d58833001d00164f5800700021ccc00188c315d22dcc0068277002614dc5bb8783005e002c00080070e66000c06688c313d62ba45b98277001a004c29b8b77005e1e0c22c8439007a00944d38319156211045508b5103020b840028a33003e006a005cb790566221c1e2818116fe045432c805d00162df2009c9eb0006001c000873311862ba45b98459001a06a40d6825104b21ff43c98019000611640068161063a20f44d3801316f100665bb882b16a200bc0c089ff055e2de431b80d3134d003e2558b7c8017000c3998ae916e62ddc01080cd04ee0e6c0b2882b0f0602f42158027020e08b440388110016221c3ef89a5142a2d0449a85d302bd002e5bc846d007a218a003c00d00060e745be80070066230c01187350515001e0168b7704ee000c06680230e6e0cbc006800f12e6001c17e8057133e088c2d08099006e2dca003c00d00060334000802312e6088410f843716e623b44718af91b6200b439b81771d9e1c841b1802900662de43708eb914d624c4574800f16ee09dc19788c3006a07ec71687091c02002c1b2811f04fe18346f58d9f000e3e6c377803b0232003400180cd004625cc110821f086e2dcc47688e304ee230c0198b791586001c00c8f0d0636053401f8b7f078e220a00cc19903223b3c0068003019a000401189730e420d8c0198eb914d636c4016873702ee00a45bc86e1126238b45bb87091c02002c1b2811f04fe2ba40078277065e230c21b803503f63e6c3778221043e2dcc47688e31e4218346f58d9f000e280c79480dd0032135c4fa8d2d084228ac04a837110960434172839b0bb900ee7908b7915861b8475c8ecf0a82346c0108d2d02b60d9c2878f0d06b218641834037886e033422c88ed14820fac02080c70d7d00d65bb888713d61f944d2864913121d4447f4033800603340118973001a088410f8b851aa22dca011c00d00060e740118b7c80630bf4124825f0c6e0264336402391862ba465a800115d2230c01a803716f600c45bc89d310e22dcc00680331336008c5618219000e00b408782490c660a2a011cb7b13a6279c011403796fa003401980030442087c4618ae9006e238c65a4037800610dc3938b72806b0a6c00180cd150e230c5be8ae9196900ce0188b79000603344618007001a2ba441b812f0b2a2dfc6b58b7c8063000c06688c3000e00b45748025106e11045bb800115d2000c066816316da0c0c2b68b7f0b421c0421289fb036618cc17b86230fde07b412940258006003410f8221170a35445b94007801a000c066802512e6087c13b803104422dcc22c81b316f21cbc39a8ae90b1a00cc0068003019a00944b9821f04ee00c41108b7308b206cc5bc8737153a053c3938af7000d00ce1c18b7c804b00944448b7c804b2dcc00180cd001a09dc0188ae900562de40128b7c806315ac06d402d800603340068217118625cc3148ae9196a2df2015c439063223b2003cb7b00062df413d8006804b284c5d4400d804a00345c08b7d142600ac39a81ca80572df45618b81142622c45748ab8801b00345bd802519922df2006c02b001a2e040828b7c801b2de401e8003170203340d784f508da0c640f9800c80572df40128b810f120cb2012cb771702000c5be802500562de40168bd31702284c00180cd007a29d446a806f0c8e018c5bd81af09ea0032016c003019a230c5c08b7d14262ddc13b8b7304d61d3c0d789408057033469c802b0e6e336a015ca1315d234e43148688804b2ddc5be81b704ee2dcc13582190659007618e8bc480372dfc2ca80010e422ba4001839d1186093c5a587890ee2000c5bf85950e422ba41ce88c3049e006c0c08b7d19ea0b845098b9e80372dfc2cb872115d2085c001839d1186093c0378b7c802b085c29e4013916229945bd89d30cdd003e10c88051ab500265bd8b3316f2230c0ad8b7312260174087400796f223945bd8871164e1adc02286631166015459a40038006002400980070e66287c571800f0a5600542b3826116f61bf400e8445007a09dc0d78403003500761008b7c802b004c0128013001200545bd80070f222ddc0ef883316e500565bb8013001e14ac0048007143e000c00a871b07ca1bfc467801d00260024003801515c617c45be401d807a2df403c801d001900560018445001e14ac00a8003001e0c44222800700122afc0f98964802b09dc01e84f5035e100c00d400f800e0004571800900261ccc46184bf0852003c015801516f900ae0098733000e2dcc00484bf0f222ddc015883303bd00ae5bb800700261ccc00484bf00062b8c461842916e602fc5bd84450056001c00988c315c635345be402b84ee00f40d788330cea100c2bc807900961c0c274831f04261d3a00acb49034e13ec02181c6801f) (ReplayFast.packedGroup 4 0x2dfc00989c90e860c0a009c003178a0012008c003000a001c1328b788017001c0018005001e2dcc6a2882b16ee09dc29b81a90fe214e43998833019a0044005805b0c41003e0018007073a00141328b791172115413b80cd16fa2b0c0078219042e087c11089c916ee2f14266828b16f610ec21e82e70e6a2ccc438831b13361afc0ce82ed00262ddc02e89270fc625dc4bc8398802700245bf8205141219f2007c005000e000c1328b7916fa22e40668973106e35ac5bf800d045d00265be8b7b16662de42ca8b4f07ea27e400482d514260b6c4788587028e1602006c47f14260c0a005cb7916f62df40fb800a80032df45618871166609dc00180cd000224bc4e988b90a96297c0408a250836273418d828b0dd21bd40ce876b0ed9002e5be8ac3166624bc13981b50a962dfc040801503ca11fc1ab4007800e22e40028003019a2e0400388cf178a2dec49c8b2704ee2de421c803d144a26c40ab8653154e2a7c169873b031500265bd8b7d158621c41d68038800f00245bb800716f633245be40079702000c002800707162d8c5be4009970200245bd8939001619ec5be400b800603343148b81000e07dc5be4009800a007400140079702002c5c080070012333433d8b7c800f000c66d83b103520dec003400b96ee1e240058b7b19aa)) (q (ReplayFast.packedGroup 3 0x60018007073a00040088007000a000c132804880032dfc003801116f6000449785950006001422a82f307d609945bc8939135a26ec0078733019a2df41458ac305ce270c424895d002e0c84266843b00110006007800d16ee1e0c5bf801116f6002c3998007000a000c5be8b33017a004c00089851586099422a82f30b2a0aec1f587e30dea3582009c007000a000c1328b78801b003c0088b7b0e66001c0028003042e00344dd83a513862df41328a96801b2dfc0088b7b000e085c0f0800500062df4132800d16f226141ab4011801e1ccc008801319d22df2009c003000a001c00888b9001e1ccc5be8ac31386) (ReplayFast.packedGroup 1 0xb7516e22df40018005000217045c085c3020900160018b73019a09dc00085c10b862df45c081b714260cb410c87890f2a1e645bb8b93175d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000080005000000000000010008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000080005000000000000010008000000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000080005000000000000010008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 100, 156, 158, 175, 207, 219, 235, 250] 0x400080008008000000080005000000000000010008000000810200000000000 hsat ?_ (by rfl)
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
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x10d1ab) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12b8a6)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124818)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc53837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4581300)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11a804)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x123816)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x106e06262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ba36c668cb)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe5dc4250)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1308b0)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbcd722e2)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12589a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10ce12422)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdedb624c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e8ac)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xea5cd252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd1d9c244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x105603262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf1ddc256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xfcdf23e2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xee5d5254)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd55a3246)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a264)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1be36c6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d88a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x15623445883) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12681c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf24e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1131ab) (leaf 0x149862))) (.fork (.fork (leaf 0xee1d439833) (leaf 0xf0dda256)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4d62234)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xed5d3254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd45a1246)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x132834)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1025fd260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10d613424)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef25c)) (leaf 0x10d1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x128820)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10c611266)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629451883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd5da4346)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10960b414)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16625449883) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xced96242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c53867)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc157b2f4)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8569236)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10f1ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf05d9256)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x124898)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4561234)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xecdd2254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x123896)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x107607262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be36c678cb)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe65c5250)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x101dfc260)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10d613266)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f23c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7506a)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfadee25c)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10c16d) (leaf 0xeadce252)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04262)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c124e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba56d236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf25dd256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x15224444809) (leaf 0x133836)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12781e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12f82e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xee5d53a8)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10960b264)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xce595242)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbf57723a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12689c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e82c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x151872))) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1318b2)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe3dc024e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11f88e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeddd4254)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x114a27)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc4b837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1328b4)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe6dc6250)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11d80a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf55e3258)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef3dc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e639471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12a824)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd2d9e33a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x104a07) (leaf 0x106605262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14585a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1288a0)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b45288d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12c8a8)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10ce12266)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfe5f525e)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1141fb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd65a5348)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcf597242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa67cc8c5e9fcf3e6462e4fe59f32316a7c4cf8916f13f8e7c48b769fc33e245ba4fdf9f122dca7eecf8916e13dd67ba8b6a9fb73dd45b44fd99eea2d9a7ebcf7516c93f567ba8b629ef33de45a64fd39ef22d2a7e8cf7916913f3e7bc8b469f9b3de45a24fcb9f2a2cf27e4cf7f15d53f1e7bf8ae89f8b3dfc5734fc39efe2b927e0cf8b15913e167c28ab89f7f3e1455b4f879f0e2aaa7bdcf8715513e4654d8f911ef62a327decf9115113eee4bb845a9f7325e40f54fb792ea075a7dac97901f13ece4ba80e49f6325e40444faf92f201627d6c7f914661ff27d5c81510521ff27d4c77f10521fda7d3c4a912a6190a7d2c2651e993e8e27f850113313e8634f88a910d13e7e34f88a90d993e767ab844d0eea110a7cdcc750d7631da7cccc571eb631627cbc5f90bf617f42ff8f530ec21d8c4cc4f77825a260a7b8c9790a8203e27b9c07b00e93e065608ac31efb115c4c24f7996823d645a14f7596be15045b04f83969e26f45a84f8996da3d845b74f8f965e2cb458289bb160d3e567ca8b1b16553e567ca8f8f1efe2bb47c68adf1f122b3c7c28abf1f063dd47bc8f7d1f023dcc7b88e131c22293a7b8cf7114b93dce7b98a6a9f033e0453a4f7d9efa2a0a7bccf7915253dd67ba8aa29f073e0c5584f8f9efe3e347c58f851f0e2c045818af115d62b6c56e8ad315962ae45558f8f1ef63ddc5458a8d150e29ec7538a789f1f2a6c7c78a969f2b3dfc7c68f8b162e2c645828b071f262bf45758add15922b044d88ac29f272c1c5828aef136e2bc27c8cf9114ee3d5453c4f919eee29ea7c7c4dd12fd3dfe5708f5f15c53e367c58f8915993e2e7c58f8d1efe3dec7bb8a9d153e2a5c5458a8d150e29ec7528a789f1b3e1c5564f8b9f0a2aea7c4cf891f0e3e0c5574f899f0a2af27c3caa51eba2a9a7c2cab31eae2ad27c1cf751efe2a827bacf791eea2a427bccf7d1ef22a027becf811efa29ca7c0cf811f0638447078a4c9f073dc452d4f819ee629a27bfcf751ef62a3a7bacf791eea29fa7bccf7d1ef229c27becf7d1efe383c7068a4a9eff3dc452c4f7d9ee6299a7bdcf751eee29f27bacf791eea29ba7bccf791ef638347058a489ef73dc452b4f799ee629927bbcf7514da3ddc7bc8e091c0e29127bccf7114a53dde7b98a609eeb3dd47bb8e0b1c12291a7bbcf7114a93dd65318f7392f2297a7b8c97514a13dbe00489ef00153db600489ed00153dae00489eb00153da600489e900153d9e00489e300153d9600489cd00153d8e00289a9000d3d8600289a7000d3d7e00289a5000d3d7600289a3000d3d6e00089a100053d66000899f00053d5e000899d00053d56000899b00053d4e4bd897713293d464bc897513253d3e4bb897b13213d364ba8979131d3d2e005897300113d26005897100113d1e005896f00113d164b5800a9e8725a40054f4192ce002a79fc96300153cf64b0800a9e7725140054f399286002a79bc8e100153cd646f800a9e6723740054f3191b6002a797c8d900153cb641f800a9e5720f40054f299076002a793c6cb000d3c9636480069e471b1c0034f218d8a001a78fc6c3000d3c7636080069e371afc0034f198d7a001a78bc68d00053c5634580029e271a240014f118d0e000a787c68500053c3634180029e171a040014f098cfa002a783c67b00153c1633c800a9e0719dc0054f018aa6001a77fc551000d3bf62a780069df715340034ef98a96001a77bc549000d3bd62a380069de715140034ef18a86001a777c52300053bb629080029dd7147c0014ee98a3a000a773c51b00053b9628c80029dc7145c0014ee1890e001a76fc485000d3b7624180069db712040034ed988fe001a76bc47d000d3b5623d80069da711e40034ed188ee001a767c475000d3b3622080029d9710fc0014ec9887a000a763c43b00053b1621c80029d8710d40034ec18866001a75fc431000d3af621780069d7710b40034eb98856001a75bc429000d3ad621380069d6710940034eb18846001a757c3ff00053ab61fe80029d570fec0014ea987f2000a753c3f700053a961fa80029d47001c1f980049d43001c1f880049d3f001c1f780049d3b001c1f680049d37001c1f580049d33001c1f480049d2f000c1f280009d2b000c1f180009d27000c1f080009d23000c1ef80009d1f000c1ee80009d1b000c1ed80009d170f5c0044e8987aa0022743c3d100113a161d880089d070d840044e8185fe002273fc2fd001139f60fd80049cf707e40024e7983ee001273bc1f5000939d60f980049ce707340004e7183960002737c1c9000139b60e380089cd7040c0024e6982020012733c0ff0009399606e80009cc7036c0004e6181b2000272fc0d70001397606a80009cb7034c0004e59812a001272bc0930009395604880049ca7023c0024e5180e60002727c0710001393603780009c9701b40004e4980d60002723c0690001391603380049c8701940024e4180c6001271fc061000938f602f80049c7701740024e398066000271bc031000138d601780009c6700b40004e3180560002717c029000138b60028027000d38ae0028025000d38a60028023000d389e0028021000d3896002801f000d388e002801d000d388600080170005387e00080150005387600080130005386e000801100053866000800f0005385e000800d0005) (ReplayFast.packedGroup 6 0x438c80c9065219241cc81689c106b642ea832c981131a231c3288ef70aae424c850882f20ca262423990971ee243a4239898302de04c41a990b8a1d317b42fa8251074e169c86890b89ee3260c839902d13820d6c7888f4f08922612870d0e120d63dc4864882f21d213bc24884e6a1d325f44078981118e20bc83f90bd21d2424c4c088c712fa203c87490a11dee2604463909712fa124436884c921c617d47648eed1e9e3c441a98303065d43a680c86d10e213dc67188e2f1c86438423989831c4a388c70c8e1720e640b44e08f7101f600640458fb0a1a30c0c1c250b193ba0e32871c7110e9241a48294f118d6a3c4444e50659302194484b90410d3a11442259064a1bf260484f897ea1b3262c86c8039006e25f44bf908d130e19ac4be8981211a261c4ab848f0ca2169431e50aba142424c44e5063a126436a86ccf551eba38c47178e33006e00f47218039130625fc4c090d92192418c4c190c908e625f485590dd131542ae4c19073205a2704817854121c241342d689851266112422785ef203617ec8558896a1b34364417897ea1571abc7a950dd93064324816834f06ae426c83989c1205e15044be880f130219448618ed709b6136482b86b50d5e3d4c86e897d101e430c26d848f0aae18847a78ecb2155437686e8ef6a0cb3d3c7a985571ded436686c898aa1c3261c4c181b520e6059482650d9806e25f47aa8f5d1c6238bc719803d1c8600ec01c898312fe11cc83f880f21b243844be880f130626040da81bd02de261c098865120f6430c1a98359069e0d6c76b84f309ea421c83290df118223344678ee913320cc442790b71162228435a908b21ad438687090b521c642c42a0813106b20d6c29e90d0a16300e44c0803b007a3d7483888c7216143664be847320fe203c4c1898120c641cc81690b50a8227041ab834f06b643640b2904d21863b5c86e90daa1cf124436887ff21cb28f483750d192fa203c86890e392fa3b5c24884c8a1c325f4407898120c219644c250dfa126426480c86d10e8941964c0907b21863b5c4be865121b6230446688cf20ca433286ec8c1119a233c83290cd92fa430c27a84f3210e433286dd097213242a485390a11ea543668248933209a16b42f550d7930e12744a9863ca1ab1274869c9530da21fea868d0191ea61abc3688744a12b42546f450cfa12a379a866d0ad216d432e45388a51331432633881bb130d431e24884c89dd324b449289989e2f3c5c77450c59e463c9c38650c392fa194424784c89e373c6478d870ca183260c18d8313026142fe2fd85f4a173425c4c086510ce2424c8508ef720fe155c84c90b9113a42f639587230e2142ee2a09097130219448508ef70aae42e444e86b51e9e11244c250b99e223d3c2248984a16f25f4328848f210e132476b84f309ea3d4c4cc86af124a22bc45050b5896a12f427350b39eba42cc2248984a16724cc84b901b11423c8c7a9844f130942c677e90970d3e3d4a857c80f1dae40643688710a10f253c496866f12d942b68568999210e22c444f50ada14e225c458892d13313bde4c085751dee15ca855c6d1100542868508980a1531abc79190a79132290c44e505b9db6416a77ecefd1df215c2852c4b7097e139a82dd05b1ea5424e8498980a13f427c4be50a38916110a850ceff1df615c284fc80f20d6418282dd05b1e4a1c3284ed09b1315416e76d905aa137260c1ac902ca1331c743948710a12f1c3c517870ca12b378c7b58de4a0c7418c4be507fa0fe25fa849cef11de615c2848d08d1315423e407906ea11b0f241e6880f0da241ba845c5b10b5e3d3a844d01b11f9421e492887520ce2664460857f11c541d63c29074a10b18ec5118640a1071d344608710a1033bd47a9507f89c22814271507d8b5616a47a75061a0c225f283dc97d0ca2123c2635079892e131a83bc98702aa4132831c80f20c6194481f50758f063d3a839c135130541c62fa8a210bd941be248906d905e1fea835c659130941a676e8ef91ea5419e3a5874d133141964278330a0c7261c4be819512fe198c830c4c7140a131282fc65913093ba67748f4ea0bb3b7c80c8f531e421c3282dcf211ea541665ff81791801415e39e8a2f0e7541564be8651207d414e4c085710e223bf480c50518d46244c432504f832a261a826c191130d412e3bf8829100141262d289330bd5411e3c38f4ea08b06644c3504387122632820c6cf0d2e1c3a81fc97d101e1274263503d9ea640643568742a077020422c8988a073260c07b83531eed401e1049006a06f245c47f50358a7e3d3a819c19913920652812d0250cfd40c615582a71ea140be46a902d825e260a815c949122223344b250299ede2534469892d12d9409e4c6890d124a4072812c60f2047183480c50218caa196c4cc501f8e7e28ac3a1501d931a241451e8900a03721444298f4ea0331d3c3a48f52a02f3c5c4238f4ea02b10443a78712a027132c4be50118606403e1d18384a0171ef4805500d84da09bc7a6500b8f7e3d4a804c4cf12f9401e1028f4ca00b01f42e05003874a0e12800c6a11152219a7ffc7690eda3d3a7fec3851ff709a41338f4c9ff326243cf8f210f453fde1cb85c09feb096c12b8f4c9fe701ec05e4ff192fa0b9c04080bc9fdf097c12e8f4c9fdb381470a4f999f32318a7f5cf9918c1)) (q (ReplayFast.packedGroup 6 0x3bbc87b90ab127e1aec14c4ec99e9e3b2476285f4a20f09ac131849121d941764be880f20b9417e5da8bcaa1eb00e487a88c7130143d672180391c6238bc01b897d007a43647aa8e331eba00ec87c90f520be25fc4c09107216a3b144ff90db220a410432c8984a20f00f401b897d101e00e44bf898120c219644c250419efa3a7c4c1880f1dee410477e880f1302288486b81b1220e3dc47b684910da225244b288e52205410687b85a50b52164c83e90411f7611741f385610ab5440e4178802a1b714f449990db220542d64c18981216a424c77e8f3d20e2432488250b58ca2198c4c381950cea42d279ec9330a7a3bf485085ef0b56440a7b8c927125e419c3688710a0bf25fc4be898120be3dc477b9093101e41844c190970d3220bc24886d10e22420c79e84c90e963b1427984d720363d3c81485571316261c0da902d205e0d3c85689851eda40aa79ec97d101e260c4c0905f20c23cf44c4882f21ce3dc484e8e9f20c5427683f824d219241cc84e902f20ae1aec35c829902ce413486e898a9e7b11544c25063a17a418a87ac037007a00ec01c898121ea25fa73fc4650be1443e29f9102a16b12f425a90b5221327dc27550f592fa417c4be880f20b943e67188037007243e4719803b21b2390c01e8e2f1eaa43d4884897d130226344c1897f213e43f44c0898d118e203c84b906b1dee3bf48498f1b130e43fc34c910f219219cc4ff904d21f626140af892b074e14c42248f4f1dde39fa887c981131a231c83590932142203c84b86991dfa43fc74f8ef7221e11ac7a785271dda3bbc2b890f70afa24ec4958f3d08aa261279ecf7d1072425c4c6898904a23cf44c6898904a21a944358397058a09ea79ec6d109221ffc3fd87110f16419c3c68f3d07ce11742e38fbaa21f20e484b85f51dda3b247a78f11217a41fa886c98b060642ce1a890aea1d31e9c4c450fda1fa262a73fc981131a41ac2b8857f0afa20e477e902f215626142e386bb08aa2624128829d1cfe0ab448f90e8a1ff11c449e90fa9e37260446390970cd6155c78d846b0d323d3a78dc5f50b1a261287dc9870bda17bc864815f209943f618190ef86a642ba884c97d130241ac463897f12fa203c82ec97d0da2124438884c909de406282dc97d20b6417426250db9302428478086510cc617cc4c385ad0325435640790d4a133064c4c350f9a1f200e44638980a1f343d472180391c6238bc01b803d21b2260c01d8e331eaa43e44bf909921b643244ff9073209a15044c285ad0bf624cc2f750db92fa260486d86591309436e4be880f212e261c4c1898120c242848498efd20e23b142389103220a06c488390db2142424c88190971072439c17689df1306249c4978937221204c4850898113160cbc4278317053a14cc351886b0ae22624487857f055a43a286dc5f30d3241f284cce31006e25f401d8e2f1eba00f4721803921f2260c4c3897f1072203c4c09099219241cc81681950a8227044c2866320c240bc22790db21dd426687a8e43007238bc01b897d007a3d5401d897f1302426432c8984a1333d7484c897d101e418487e90faa13324cc4be8f5d101e418484b90991d9e3b147a9901b1e36431434890fea13320e4407907f213242f4859510b926614f42f585f308d63c0488150e9a0ce43a44cc510986a6262a883c4f30afa19fa882c98320e6270481651039266406c880c89b1456227a87fd035113543f67678ed9130641c42a0813106a6262a87dd0970d3e3d4a77ecefd130143e687a803712fa00f401c8981007619442d2897f0cd643e449990f6a1f325f44c090550cd620e42478f5d214a203c7a9869f212d43de4c090931dfa17ca854c557219b14b429250b7896e12fc27250af865e262a852cecf1dae139a745cdbd1ed236fa873c80f21cd3a267678ed709d943be7a990190d5e1b443a35077938a064a87ac039007600dc721803d1c6638bc7188f5521ea260c4bf898112fa3d7483b898321de25f44c0898312fe417c7b888391eba123c74489bf036a06fc098908511aa08ec2ab8e8b1d9e3b1480d8f4f0d9e1ad439d874509aa406486186f321553a2e4c0897d091e262c41c8e8b210e3d7427390a509c213cc27a90af1182233446789991dd20cc442a90b71162228435a908b21ad42be76b8f5d20c642ba744c97d1302260c4bf905f1ee220e4839902d205e1504744823b101e430c76b90cd212e436c85490571ea61ad477b85571e9e11244c250ef930e06d48398169209941de463880f20ee03dc0988353131541de4be89811306417c83b89bf036a04c44c388d521863b5c8785077931a25f44c0905f20e641dc817854121863b5c87750f5806e25f401c898120be25fc01e880f20c143ce4c381b520ed43c684b90ef21261a7c7a950efa12e260434f8f531dee42842ab8f111e9e11244c250ed8da21ffa875cd19055a346a85ccd8d1b1e22cc45a8f52a1d313d442050cd91822334467898b06620d3c42a90cc9ee3260c07b813106a6262a85dc251071541964808a23120d438e239897ea1c333ac68050df9ab23d9c6ad50cf9bbe433a86cc98b21b2263401b897d21be0f0c1df880f0da241bc4bf50df9c5e38cc4c190d9131a00e44c0803b006e25f4721803d1c623d747aa90df12fe11cc8708981118e25f440789830ca2430c76b86d10e22) (q (ReplayFast.packedGroup 6 0x25f290cc0c312f9485e7aa8034a42b04c44c152139ec607f2908c11f1301483e08c8980a41b046c4c0520b823a2602904c3371315481e198898aa40b0cd44c552038666262a900cf590a4947fe2bb8980a3fb15c44c051fb8af226028fcc573130147de7b68964a3eb24044c651f3920a26328f8cf6f12d947be47e898ca3db18fc4c351eb8b8226128f4c9071319479e481898ca3cb23fc4c651e3870e26328f0c197130d477e8198986a3bb139c4bf51db9eae110a8ecc4eb12fd475e270897ea3ab13a44bf51d389c625fa8e8c641130d473e272897ea39b18ec4c351cb8c6e261a8e4cf6f07b1471e5188712a2e3231c88a88649f0b013c20b89809fa33f447c28b3716723e3c4bf8b1b16422c2c8b891c595de12b45784f8596363e1287ccd1921f2346a8e1c11713014706405849d1f5946fe10582111e9946f64be864b08aa404a861d0c3130146ee4c180f11eed46e64be8413218546de3fb8a310ff9462e4c58337066a25644eb918aa36b260c076813720e546ce41786d10e8546c67b783bd07b146be3e487cf133146b64c5833713ae0cd28b6d16d15313e167c28b24a2c345846ec51aba2c2375a7c0cf81158945568aa8ad4a353261422991a7930a17f42e251a5998e090466451a397fe180460051a1930a17ec29885c8a33f34643e08d1aa33b203c84887f90dae3d3a8cdc7170e2a231c20a8981009e25f28ccc6dd041a1fe28cbcf631ea1465661e91771875464e6068bff139630028c8ccc70ea233228c7d0e3010e17aa8c6c4a90c6d462e36e87f6a31310844bf518793160c1c8c2c35322f5460e16f82eb208e3eb28a0d01922823d4a8c0c133130545fe0798982a2fb24444868998a2f70cdc4e9832ea01f403c4c6517986b20ce28bbc67512fd45d64c381a1213145ce4c381a103263e460ae815b1e993f2e23884e09f273ae4760870c9eff0afc3e089889f1b3d542004f8b930a172450985c49f2b261448a8fc78a5e1702732ce651ce63d327e4c53d0bf617ba7bcc7750ee23d3a7bac2a9054a265a7c4ccc7048a33227c1c7fb146e1fda8b7d16f1f063e247ba8fd316ba3de47e48fc71f2a3e2c7c68f7f167a2cfc7c98fcb15e22bbc5978b2d15822b0c05384b312f93f2e5648add1f962bc45978ad309a625fa7e5caeb15b22ba457f8b1316362c9a7e3cfc715f23f2c7c78b0e9f933f2c7c78fc916262ca47ca8b3e9f072dec5c2516f97322e5c8b78b871f062e228b7cfd316b23f6c7f18f8796f62e0a7e9cfd31f0e3e14594916f1f922c527c3cb3b1f0a2c6c5924f85a2de2c445878f9322e33f1457a516f9f8a3f1c57d4fc59f8a45bc8b88f851f0e45b47c851719f022b1a8b7d15515ad45b64bf8a9508422a5a8b5cc491eca312a8b4cc831ec632128b3cc910dba324a8b2c97f1a9a20e46a751639b5623246d451619baa44546e94fc19bea3db46fb515f9bfa3dbc6ff4fc99f8e2bfc7e491551f1a2b6a7e3cfc722be3e047e0515fa2aa2b627c0cac1130a2b0c7c0903b12f945768238f4f0db21fda8adc985122a456629b85c0a2af03bc09b8132a2ab2b448718ad2a2a72cb459785110a163d4a8a8ccc119aa335c6638cc919762764659514f880e131a8a6c6d7101e1024387514b930604b4734812ea293262411382230505451e209880f212d45164c689150b2624128a1c1e30416073a78ccf1d1e32218a8a0c69d0e2d44fe88a88e7071d44f62fe85fb203144ee4c28537130a245432e85c6a273113c2e551378b8e261289ac5370b8d44ce7938f1f10cd44c64bf9113225f122c2468f4ea25b25fc23284e31dba17c2895c9851dea3bc42e1512990d228a44355127a242183c83351258f3a2622891c5bf1309448630886152031447e12582471ea144760428f509f4b09847d2511b8716263288cc2991cee0a7a88bc9810686046288ac9231309444e4bf84e51da244462788f52a1bb13344be5063812e026c7a6509d861e0c347a650ad867a0d044cb4f3d8ebe1d947a94fbb93121e8c51487a49da325fc2728ed109c13dc63cf8988a08314342878998a1b722ac45388a511523d4c2838509133142d66c688ad1b1d42ae3e687d31ea543de3ff8a0d10013bb64c5833713aa0cc287dc821105a2662864c1e105660a6a764c9530f1212bc3fb50ff909e42ba878cbff02fe300278dc5870b06266277bc5850b162662823c789208d42364c385570b5e18e287ac03721ea42344bf898d131625f41e183bf101e124441786d10ff5441e36a8f4ea1231e1c36a87f8a11b262c4bf90f50072260401b897d211a261c32890909f6b125c3c487f8a13f181c3018998a0bb261c33585a50c7941ae3288638a1f31f1c3e28f52a1b3260c817835b1c5f26fc0985091891e255c33585a5212218f2718c609133143d671990f5131a260c87e89831c6238cc01b803d007600e44c08e2f21b243e44bf90f5131a25f483588c7101e390c7ae8e271c4a3d5470d8e19105e417484990a1213e23548178a2b026242bc4c589bf1f6a0c4407e889b220e006c49f893d03de0a643688fb90e4a1c4284fc981131a231c4be906b213e4174849880f212e1a6477b8efd105e260c78d8981131a231c4be906b213e41744078e9f21e243ca78dcf1b21fe441c24884c91d9243244ff84d9205a43ec49f829904721aec82b4ec99dfa424c7648ef71dda) (ReplayFast.packedGroup 6 0xebc8f7531f8282051c818531d82a249ca98dc8a911563d4a98cc983261e40e2938c69924e14c5e0408f7d9efa25f298ad177036a4902717c9831c5e40b2989c207013a4bca988c69b24e14c3e0d981bd132d4c360e99238a61700fc04e92169cbb397c72e925ca61326341d2925d260f05640ab8f4ca60b45dc0da91caa607199c3229240a60304dc09d9030a5ff06840d69240a5fb03c491952fb86160c247a652f9826e04ec7a852f78e021c1c43252f5836a06840cd52f38082485a978c4a123b54bbe175881b13114bb610982151e994bae425884d1e9d4ba62c98984a5cf419c3019018a5cb212c971c6b324a14b866938d2921d634346778cf8a5bf26244048f70a05720347b6865b2055487e4be921f135e486a96ecd731b053e066b48d451f014b6e68f8d30a5134a2468752d999ea343a96bccf51a114b566668ce2a2cf459c65b52d3994632da8b4cca3197945ae8b59168a4f7301460d527f980a3082943d27d17dd3f965ed8bee9fc32f6c5fa4fcd9f9a2f2a7eecfdd174d3f9e5c68ba6a5173f745d05291971a2e82947d28f252234ca947d28d251e3482946d289251a342a944d289251633da944d195251233928cacf9b232a333a7cdd1671f3632e28b3d1671fce3f847f28c6ca2cf459c6524fe7a50a3f9c9438c32a50b4a0c9428c1ca5074a049418c06a50349f49408bf0a4fb49f493f8bdca4fb3f3493e8bcc9f9b3f547e68bb69fab3f747ea8ba29ee73d5c70e8fef1ee53f767ee927b171d4b467ab809700f6054c03a510f9d263a3c88750a99eb221342d790a8a59f235c2b252cd92ba14528b0c1c501cd3f060e2805aa2c70bec0464fc5879e07b27e9cfd31f8945567e98b2122aa458c59a4fdd9fa63f747e08b229d173a2c8b05293a526458294bce8b252d4b2e9499296a593362c6cc52c79b16365a962cd891b2d4b0e6b78d7ca58335bc6bd52bf9a7a3dea95ecd171a594aee68a8d2ca573345c69552b79a2a34aa95acceb1a054ace6768d00a563330c66c52af998a3362956ccc319b54aae6628cdaa5533f3c6574f99984e3e62953cc291f314a965fe8c10a5472fec60852a197fa304a94fcbd317cd45be8b78bc2a53b45bc5e04fc596423f727e9cfd31f8a2bda7e9caf316193fb66f68fec9fa337ac7f64fdb9bda37c27f1cdeb1be14a6e94d8baa9f0f4a6c5d4516fa53645bc5d64fdf9fbe2e4294dd29b1f0e3f8c7ed8fd11fa62d6a94dcfdf17294a667ef8b929fdb37bc7f650959bc242528b0cdd122c14a5e6e79160a35737348d552959b9646aa745cda71d154a4e6d28e8aa2db368c8b651659b4245b27decd9f1f793dee6a58f7a9f7f35247df50df9a8e437c8b28d52a1bf437c6af52919a3a4a3e683928d99e64a2e67092899996465665a8f9ba2ce32827e7cc731f9d3f5e6388fd69fb331bc7ec516998d63f828b3cfe522ce45a46348f9b18f145a68b48c86a2cf459c64a4f9998723e627f5cc371fd53fa661a8fe8a2d730c47f34fe5a50e3f948b58c2f232a30fa8b5d16b18994a1e60c928598064a0e5f6928197b249fe5e4927d97663f365cf8fd5a4f62e2a7eecb3322a949ee8b1927b1fba3f545a98b311f9949ee5bd8b7ca2c72c7c7e0caf316113f0e5438fc2a2bf2a147e14fed9fda457c7e08dfaa2bf457c7014fed9fda458c7e08df8a2c7457c7004e8b9d1636ec8b18db09d173a2c6e2516da2da36e48b18daea2db3a2c6e14fbd9f7a36dc8b18dac9f7b3a2c6e04f7b9ef645946ab4f7ba1be358a7dfcfbf22ca35527dfd0df1ac13e067c091651aa13e0686f8d5c9f9f3f3c7c08f9b19013e068b48c8e9f9f459c64e4fd79fae3f3c7cd8c7e9f9f45a46464fd7a2ce326a7eccfd91fae3e6c63e4fd7a2d2322a7ecd16719313f867f08fd91f3631ea7ecd16919113f868b38c969f333e647f09195188d3f868b58c549fd73fac7f0919518893f868b58c529fd33fa47f0919518853f868b58c509fcf3f9c7f0919518813f868b58c4e9fbf3f7c7f08fd116ae3f627efcb7b170145568aa8fdf1fae3f3c5aa515596f62dfa7e1cfc322aa3e047df8f7b1f7a45b293cc539130949de6d988d51b69409641c897e9ecb3d9432290249ffb26341d08ffca4eb26341d28ffca18701040218045218549ce7ac80f101bd49c67ad86d90d6a1a3a937c5cf0b9a225a8a1cf5b228543367ac90cca1b73d5c0438074a0832294453904121b549b67ab807b04a601d2843cf5901e6037a85bd0b712fd428e7ab90a29edf3dbc843526ba2ee0702862c98d04d6400a7cfcf631f3d4046808898ca38f3c8c79391c7218945ee8bd898aa4d312bc2cc8f9ca4cf395c729829ca4cb1fe45058800a4c726142e489fd0b8d49864c6838f13920e22852d0a512fd42168428986a4bf0e344c6525d870a263292dc38f131949662e28984a4af170c4c252558b922612929c27b131149467ad868ea49f3da44714f6b9ed6251a926cf630d99492e7b683d2a49303044be5247898e25f2922c4c512f9490e264897ca48318f44c3523f8c72261a91ecf5f091148ee3d08988a05320b48144fb1a1c63ec291ccf5b039d48de7ae8436a46b3d9c42052339eb2037a918c279131148be13e8988a45b09fc4c4522b85062622914cf670601489e1408988a44b3d842aa52239eae01d2910c0bb12f9487e062897ca43b02f44be521b817e)))) (q (q (ReplayFast.packedGroup 6 0x35b2a61c49509323d3aa60c0f5246552fe25187890fed52f68e18e43241541164c391e113724112a5dcbd517bd52e630b86131ea552de4c2858d296b17f47c554b39ea64c6c357889ca49323548575219a43226ac92453e98d6a4fa2a58c7790ef63d3aa57c35301e63ddaa0ec93312265072a56c98b06b242baa23c80b288d40ee81d8984a95726342d2893523dd52a659784f7165950264c48cf121d65022a53d31b10864402a52c9870b4a261c82e866b142e18daa51c843263621aaa50c987293f06d48f0549da16a364aa4dc981080e526632c91f8a8df3634a378d8ea92f3f0ca008b9d1f9952564148802a92720243fc54918832100c7c6548f93160d0c902548d81ee4602a45d1a51976327c6535489a12a4a54867947ca90f17b450c85ea9f1f19ac2d18f8ea90b440435c90cb11a6225aa41c6cf0da63d3a8b7c595130951ee2fe84650bdd52063248984a53b500494e9481173651fca3d916ea9033e1c8b7547fa7f22e1a8afcd651092359aa00cb4f24f22d427e1cfc3280225f420a915ea5df350c6a092ef103e25f2a3ecdf31fd951ee7ef929aa8f3128c23591daa8ef069c9e991eaa8eb23e44778896a8e7262422987d3224951c602990f5242d51be45e88bb1ea53b3e4c285fd234e3b3c2f8546d85c60ba44cb546b85da0b5a81ac97f08ca44b42f5841f206951a64bf84a308d64762a33d0e308e20a72a32d02510560a8aa31c82f12fd518634f87171e4e218aa2fc2df05ad3a9e34c88649d8f3b1c7538f4ea8bb07a417982a2a8b7128c2538f4ea8b300fc90b54579d6a3afc8e9545590220b7c3ff54539d4e3a948eb5451a3ba3acc8eb544f9ea64ccc34f8f270e2d51364c2853524ae3c04433538d92fa13c4207938d289727e4921539d88ca4e72a24c4f309ea26629c6d38d12f9511e22a8f70a88b27ec8745443a86a27e4996544192fe3d4c20e9112a87f25fc277846523b950f687a8051242d50ee179902520324f6499b5439930a3a6c74f853526663c0489b543786a60ce2851c46b21454cb64c285fb265950d64c285fb0a6a44daa19c6570cbe419aa18c7111e3e1c3aa17c661209d3be68f58ef924b150b60f29238a857010c90b542992fe11c483f54278d6a3d3a9e1c0832785509627d84f91331508e4c381a1209d508620e897ea76f40649db8f52a767339c67f8d112765507e80c8f530d3e1c5aa0ec84323e9506e499935ca7af4f5c38b541988e217daa0bc2431ea150564c381b52099504e3499250a82336046c8540f975e052c5d8540d8a8217caa05cb9d2521502667c94079a1a348a8aac98524ae283c92c4e7fa03244f473f4f8f88d617aa7e9cfd31f1e4552a02c9151309500e03f92f8a7a706849e98984a803457c7c28fc2a7ff2ebc2c08bb0a7fb363445e8d8ea7f74924720921ca7f32ebc09f8bb0a7ef346415a8d1aa7eb35d46c053f39fc63f429f8cbd717bd4fbe5ff860b180142ae68c90ab1a354fb62f88ef50bd54fae8748edb1ee14fa634b9250a7cf05440a98f4ca7cb21748f553e3883a1cfa9f0c9870342413a853cef51e02429a9efcc650d4a319a977cd4125de350a9eec1a5033e265a9edc52724014f66812901f083a25fa9d9d2bd25c24afc69c92c11f7e4eca9e3c5f9278d4f5e4fa8714a7ab14d44558862a6bb17ec9ae53d38a6e26029e8c1a11302069c89a8984a79f40ec22a921ca79b2cbc59680c9019a3d429e5d2011e9d3bee77d9136a7931ab43dd53c78bfe26629e2cd111a4d4f0e03b9222a783262c106937ea77f015c98553bd9d723ac48e953bba0323d4c9dcc6ad0e894ede34f8712a76b14bc7a74ebba3f23aec8fd53b3a58a35b49d693b19aee4ebe6c28d929eff3dfc7a853ada596459484a92951fc6433c7e853ab9d6e3b048e953a98bfa3d4a9d3c1b9132d4e965ef8bf2a74716248fe53a18e222894389539f93160d4c857539d8bfa17c29cdc5fd08d217c29ccc97d081e1c449bd8ec113f243729cbc44923b54e564328efb10d94e4e2028f8ca7231a8c9c7c70f1d7a1c5a9c6c40f09e243729c5c97f09de119c8ee538993121a8c4908f70a6ff4dfc4c553878826231c387538588da476a9c1c97d1032104c4be84550cb2491a9c0c987033e06c48ef537f86b242ba9bec6f10df621b29bdcec11d7a490a9bcd1eb1db244da9bbc97d09de113c8095375a6364cca9b9c343130214dc465886aa6e3058c0b48f76a6df4d4414c536d8de61bb4436536b813202747a653698c924d24321536791aa480a9b2c8071026432a9b1c8d506b21cea9b0c86b26363ae475f91fca6bf05640ab92eca61f4c3c8c0535d8a7a17ca991c15526454d6e87191d6a6b3235490152e7a032181c973535781a2033c4cb5355a396285c920535388123e329a8d0e323ad4d3e34a86a724a14d36333866f21954d2e76891cf1d824c6a9a4c5590aae3d3a9a3c40b1f194d160799232a6873d8481853419312113449092dea67f12a44be864b09de113c4079012a67b3b4c76e91dca67724843518866a19b155c86652df93121a8c96f533992fa11442779012a17f14f485f53379ea6406499ac6af0e894cce436886b0d3e4cc629a8f529e4721ac7918864a65f201440690caa65b14d492b532b908a211c7a753298d324942993c4650bfa4c962fa8a150be14c464229310a647027c97a5321874a) (ReplayFast.packedGroup 6 0x1fe43b989892a360b9c0ea94ef1ea247aca79813b130554cea9990470ee62624a8d914903aa08844c295111302483497c8982aa3354b4a8c9509077e0f044c3895906d20dc41bd952f2a62210ca8a8e5b2a3e49e4a9d898101c2261448a886511923d0c4c187732a363d6482386d70efe261471089872a7a39d435d8f511f6e4be40ec903f1f8a0d4c1ac8fb8aa7b0a8c4bf902526061fec99788d31edd3d0e4c289152a1a261aa8ad5312a3254241df83c1130e25641bc837106fa0deca998985130e54bc9199515130e1f544bf9303265e234c7b755159eb2411ca8a85410dae1dfc47589870ff6409415186bb28ea3d0c4bf8823260654dc865553ba4f2231c4328915130954e61ac8f76aa6f193446191f6aa6b438c98b55338782210ca998915130954ce4c389592a1a261aa98c3c1130e12a44bf552f8b362612a96d5192a120efc1e0898712b20da41bd952d0b362612757c9cf245954b64be880f130e25f424e8f592a5a25f44c3864b130954b691f952d208e1dcc7578ea91312491c921903b1dae48b4917931b0d4a273c9bd8714aa5b261c24e8facaa33210ca8c552b896212bc7a75529902220249165527930e12c4a885525808e53caa91c64923d5548693c8862aa3f1a94351951aaa330f044c39519095225faa8ec93512114c5e14f89d105395466a8c93171eb2411c1e0898712b254344c3551b931248ac4d7922eaa3324544c25317a62e24544c2506b930e4d248355317aa120f044c3895906f20dc41be837b130a166ca888981262e038c4338a2710d54c5e98b8986aa233a447469511130d4c5e9198541262e1dfc477951511361aec14e897f21c6260c93995178cd617aaa8ac0f313054c5e4998908aa1354241df931713121dcc1e0898712b220247d655138c9626127bec64b08aa491a81dd03b1ef953de4c0834329ed54463249349247d543e4338a1110d954362d289331211542e3e9931b1eba0acc7a854f7809a470aa84d31713120f044c38959096212bc80d89850ee6261c2cd891712662422a82c6b724a152f61a78f74a9ff245448454fb9f5220a436d915ca62f4c5c1e0898712b20ecc1dc837906fa261ca7d94ff130252f44c250d7909653e2a7fc98529fe261c2cd864b21ae19ac4bf54ffa9fe25f44c380472a0a53cca84897ea9ff53fc81894f7246554264c384a920b9541ea799378a9f31b549945505829a053c7ba503f930e40fc920864b2a0a53ca98bd317077e0f044c3895906f20df419194f8a07f45dc8c054f9930a53e44c089871eb2232448a8537297a12c42578ea79e9e4bac75354bd922a261c2cd86491eb248fc2ac88431266411c48455019022202492954f781d2260aa7cd4f91192261c4c2859b29ee396c2a08987130649cca8054f7a466043c083811129f648548c08e3d22ee25fc920882f0c96434c4be82eb244153e6a7f9233206203a44c15505808e25f2a80c9150b363d744219375126651ec4bf5317877e0f044c3895907720de41be93172a02541446494f929ee52044c194bd207e3d744c38985122a192c32794fb12fa011c90880e324ae541c47c8f2310d63c042fe8f52aa0f518c8db503fa9fe48cc0749030aa0b0f044c3898129024c5ca7c915aa9ef232498b898729ee48cc4c18985122a03a4a5b95051eba40c2a82c84326e952f609c92f9057a0adc85654f1a9e22612a81c4a912fd540698b83c1130e0de41be94f92a020f044c383b30772540ca408981130a192c4be804729e605340a78f74aa07261ca7c93172a0653dc8ad94bd2a0a012c05b903eaa0b483409d8982aa07261ca7c931722b62602a80d501130252048ad505592fa104c82a5501a9fe48cc81880e9130553fe0709030a9fb210c4988908a9f712a44bf54f7930a038ca7b521b92fa19243278981008e486aa7cc59b130953de48a91eaa9eb49e490654f38c92193c90754f18b36456aa77c797207648b2a76c4b1208d53ae256897ea9d3464466854e78e2e4e3c7928f52a70b128c9c25423930e0f2404f9422a9cb26340aa9002a9c7093404f82f328bd44462779110a9c3470c735920ea9bf25fc8e789ff23a9537636894db901e1feaa6cc24f03ce4c32a6bc9810a6e232c8fc54d5810e49b2844c98d12664222a69cb1b1fa553462528559083e4d1aa67c69922e148c64c4923113b6494aa66c82f09521fda9d9c98301de04dc90a515f9ec23d4a9d6d1ed141a4742a22c989288a48ea93bd2771b0e4b24a4e93aca5df49dc977915f19ae33a466893b29fbf50045ce898313022e249fc8fdf174a2ee2a65d27727594a4e93b9292a57f4bbc95f4f81a2be4bbc7c04fbda4ee3ef286fd2ef21bd4a66a009298a2d74f7c8b54fd9a7be3f62941d4011f864a0c6104fd7a7be3f5a954d3df25513e1ea008f86a99350047ef4fdd9f8650047ee529ba8024a6a7cdd40127be3f0c7cd51679f8650049ef9166a50f50047e19286a50350047e19280a51b3f0c9ef9401251946567e1940127be4654671528b9f8650049455285a8023f0c9424fcda8023f0c7e64fd5a8023f0c7ea4fd3a8023f0c7e9527da8023f0c93e8bf4a53f4a7494f5289a8024f7c7e19288a59749dc9654e8ba4ee3a2a94bd277252d45b693b916ca2cb49dc8b252c3a2be4b0a960d15f25813efe9778fbe9ef74bbc69f8f7aa98f457c6b554c5a2be)) (q (ReplayFast.packedGroup 6 0x344495f8d27258a55ec9d894caac7b14aca7a5037931a1dcc81b563b931a254c3bf91eea7e330348c991a327e158e64c2913d24c558de80c914108224e82b1ac915130958ce4a083a3113158c64c58343240d58a64c394a1136a5052b15d62b147e58a2b17cbaf0b122ec2b16ccc70eb23322ab1cebb2ac647eab15c79b0f32218ab14c79b0f322192b13c897147e2262b12c8090da243daa0bc82b2c453e266638cc91f12505ab11d45b1e9e1b5c3ff5621930a11342cf91eaac3f2024b09561da076495aa7dc9531d1e3a3425894faac373d8c7a95401a8024a42b0cc351063d585e4a9908b29f9573e4c487bd2b9d58564a9950caa2b254ca8a5613905243b2b08c59d0b3e3d3a79eccc71e7a3322ae3c4a72b8d583e4c695d123dd58364c181b52071582e0d08981124251dab04c92b0bfe17bab03cc2d2b6a30aa94dd29b173a2e92b02ccdf19ba09543bb8988ac07261448a91eaa7974bac9e556018a6e1a8caffc863147e2192afecebf1ea557ee27e85031ea557e6247897eabef44541b391f2abeb11c4a284e779cea39dc91355f39cfa39ec9134ff392fa3d349b58ff2abe301fc9108e59244d57be36b9392abdb219c513886aabd712842528f4eabd304f409c8996abcf112c8ed55e599fa364c6888d851a4e55eca9655e397123f9c4c08bb917764fe45cd9290a09f261c04f81a120ef261c83b904eaa633de4a9855e184a25564a988988abbf24ec8f855dda352576e77c8f52abb309447ba82a0abaf56dc82387f6abab45dc0da85f0a33f348c692919f1a0a4b5aae9c97f08e2574c82090cb104a537aae9c97f0cd213cc8ec55d184aa1dcc4c455cf8d425112ae6c699270d572e18283072aed57260a181492061571e3bf882b0fed571633591caa783262c1e493c0a543246c7b552a5a54a4a845ff8c0117ee272c5f555c38782427492e55c1922a2192adfc255049a46daadec8090ee6200a7e7c985122a4de2947d2431dae491a842d085239a55444c64f3990ca3ce4434540192fe2c6c8e28fd29f873b0475b91d4a5874c9c80f901925ce14f42f9888510fe415a7ecd37526364454509892110d23e843528f53268648aaa5ec35729794d364bf934d26954c3e4c182a9054a4c0498754c5a196266448d8866a6df0e949b74f7b9ef65312960cf7b25813fa67f48fd89f0f3e1c5de529ba5362efaa62d4c525854f7ea628d78a1bf437c68f8d369f033e049ef8fc328024a3a7ebcfd727be3f3c65855bb9fae32b2a63cfd71955437e86f94c69f7f34ec7df5577814655daadcc49312fd56de256897eab6b56d44c28661035a25f2adac9810cba2612ad9c4ab12fd55d674d9574ab630bcc812959b12fd562640c9588aa93098caa453ada75a261a90dc64b2435535e1a194d6a7d31b3c9f455af8342069c9e991f8a83b50744c65443a8862612a17c64b285d4f6617993d8ab5b123c33384f3239d4c8e1e29322a1df43bc4c55303a606261a972c78325c956ae2cc844d25e149c64229270a2bf166c4c252f384124bca7b9ce171ee550b6105942ca70b1e049c2511f8eae447c3ac915ea1af1e1c86b5149a292261a9a2c307268956a604d9458ab4f1644223846123b54d569aa8986ab4b165c29585572401568e2cc845f088e4bc2988c77126215686aa8911511d2446aacfd16f0c5641327f3d2991fcd56768bb866b23bd566e40584910ff956668f39597879a262aa2ec24d28b947a649891e8a2c345841a55595922e479aac9c93523cd564618283071e99563e2cd91e4ab1b3ae47a9558b833a42b2ac4c4552b05561e2078714ab0b427491c55838d4624843d455818c222662abfc931203955f63ff90f7209e127c050897ca85b0c14a16557b9a723efaabcc057242d55de0528f4caaeb4c6c29a8866aae714bc900557191521ac444d556fa2ee4132aa5c9852a9647aaa3bc9850cba14dcaa59476a57f4afc960556d8db21b6cab2556b9a4655a6a638d3521bd466640491989def2ebc77b8bb0aacf25f480989f121b955962d185a11e9d558e77f8f529c5738ac71493cd12fa52a44bf549d8d4a21a2a3ecd711aea361c96492cb212a51f48679295293a4592aabd5591f5a2024aab55618cd625faaafccc70ea23322aaeccc713b2332296dd2db1f0155663bb9558aab73e0caacc2511311555e1288988a20f1b5c8835555931a478c4f0925eaaa754e44c153b990524ee2aa8c3c712b2261aaa7c97f105e475aa75d4eb15e2534aaa6c49708921644a9e5219a43225f2aa5ca192245552612889890eee4702aa3cbeb23462fcc60454999302104ca4c554581464bb2aa1d165276353149d855419b2645928abd157130554fe417897ea0973ea4503904a9f8b200450387f6a88f245ca235059922a21b2878d0f120b2265a8d0c9850cb2468281fc9850bf645527dbc77d0f023d3aa9ec78108de476a7a1c9152945396e70b820900824bdaa8ac4a929dd464e607919317d62fca8a4d1e1136a4132a77c77f105646daa9dc97d0cb254caa49c77329254bde7a69063242d547e2038f8ca80b3d64803553392fa203c2099242aa63202c3fc54b997fe52e4600552f930206849075509864640b2a96d4c51aed5466a8c952d2a123d641df83c1130e25641b4837b2a5e54c44219533280a261ca8f927925ee54ec432898513021bac1a380e1009a) (q (ReplayFast.packedGroup 6 0x5b14b5f898b06a2063404b809b12fe5b04b5d8989215e46fc0f4825107224454421917f2c315b0e42185a5126658d480e562ba46649e4b15518798162f5c7f25619ac3248ccb3fc8ad24f257b2b5fd6bf131547ee48a8984ad8b5b14b5f898aad8b260cb628f5920c656cc0c7818b031a027c04d809723f659fc8c396c30ee626244bf882f21a60baca6e87870f12592c4c58185273e0d4c738920911924f2c91092272c8646248a591051c8640c2b21c97f105e1b444c2884d0a5e5704376901ea79721342d78e8f207626147ca89150a5e186c9e5887d10d54bee29795c0ad8b25fc33595b3031e062c0c6809f0136025c8fd967f230e5b0c3b98989030a25fc41796c529ba434c17592fb0da21e243c38f4f29a226043bf964313064e7c4c5835322ae5b244c2859b1192592caa790e32d8e3e9c75489810da240ec05696031f16261493c8a13227a48448d9871326021aec42e964105395b263b989892442011c0889031210e59747389062ad8f1b44417861b1f1a1bd480f56c5831e262c8bd835313055b0e4bf882f2b6646dab3fc98d0742555c92e51fb92fe20bc4a9898d13160e84b5e925d1312592cb124fb3ad5a4714945905f28fe3f329c9c419272545867f2927fa4fe3fa2a49c82f2c495b064c696bd07425b044c452fb931648241a98982ad73262c90483531305461e8c3898d1086461c4c68985122a262c0c796bf13060d4c90488c9273e254cb5c80ab014e0634ac7965d0d4a39c4432906324f24d12ac7c98d122a563ab5ac9532d6a59028c3c18b2d7202ac053897f013e026c04b818d031e56cc8c389530136025c97d83a11306027c4c5939f06a61b74904917b1192524c4c48251244e0e44738839520c603ccb3a918124f239ac7418107069245847d95187a5f60e844c1925d24be3ff4b258251222a03ccb3a898924f2262c9cf918706a61b748c092092d82202446481070c3a18cc4c091fb0d461604b3f93eb29cd5976b258773244d5af64c683a104a2570a864d1150d4621b2b07d1e71482583a8e4c2f923915ae64c596b906a6260ab5cc98b2d7e56cc0c7818d012e026c04f96b921925af44bf90af2cba1b74b60898913b6497436e89850b3620bc33591b71d925b0ab2ec985131a1b744bf95b30c92163433586430ab2155c417965cad871e1c9b456c19012524c932955924b95af64a9898d13164becae1925f13b644544c289891306262c1a9920911925802b5bc46b2d4d4326ad996b9075a0e84b5a897f0cd626144c68953122a45148f3884b0f124da2b5cd6b9075a0e84b5a898d12a64324b5c96b713094326aca8984ad7356cc04f8097015206140c7818b031a026cb5c90c912fe20bc4a991b70ee626244c596bd06a6260ab5ed6bd13015afe183830520c55af672c898322ae4be48188e3d22095aeea49898b0dba42ca864c2a70566262448987730d4659fab5cc9811cb2263497d925d24be3ff4144828513b6556414391152d72262496f86a3101243a48648f511c8a483c90888c924f258aab5cc0eb01c248cab5bc3ad074226344a99145074226344a996b507520eb44c482a7055202a44bf81852b6620bc48a884d2d6e479c7469046ad6f260472c8e8112fe4bac4c5841f29be03340678f51215a5382acac98d0ee65652b5ac3a10b4a2632aaed55d19655ace6ed893f1bb95ac65fc9192ad5f26143a4874f2032113cae4d0692011420674d8ea31de2261432591eb226e113c840531fa63e57247ba5009a02627cc8044efb9e023bea834d1eb20d24962b56cbc522de2f1ab55c98b0686481ab54d52d1b095a9e36c86db1e9d5a967508e9d26355a8e454886ca4f749ec8b552d1810e094c96856a190121c52b4fc49b101e1b5c3fd569d9152543ab4dc6af0e815a6615089b305455a5e41587b523ad5a564649202a4a33d3c7db9250ad2747144bf8b1b29523f52a69d4d3238b47144bf50bb874a42eab48c8091ef24992b47d4c7197d5a364c4881908aa4492b45d57b2a855a260438298ad0f165c2cc8f4ead0b418c8ba523b9312449451b923aad07262c1e09678ad03102436b880f0e2959fe4c4880921d159f623887baacf755dc179963eacf30d0c9015677a6ae473ab3ad2fb210d59ce37186e5248d59c644e8a2d113d59be7c2804d0e2959b624d9352acd73fa46048c1ea23f331c88f8cc8acd3180c91256678532276c14d5665a81255a2af2d2792385511ea238988abb7469caed4feba4a6395c9154fe9ac0e3fa27c0d6071f013e66b0392a517f23e6460692a918464ac47f590e1298e4adc65f92bf19aa4b1467495e5299545aeb03916aacc7581c7f552a7ac0e4a9ab30d6071f313e6eb038f9aa2cf581c8b35195ac0e4652b2fc24d05320a7417a8f74acbb027caeb565b92165122b2cc9891ea240c40ea9226acaf12444078802acab076c91c5653853e0a7481286bb0e89399e7e78f429cd339a4733920aa80748ac91681d5280559461c983952bd1593e1ca924aac9b261c1e09628a43f25f4023921eac9709543bb8988ac93262c1819204ac8f57b47918f011ea554763bf951cac8b05d40b88f769ca303dc18f4e4b9c96394414c5643883e1b4441795d6ac830e841d691f2ac7f0b6c12682d6a843407ca109336a1cf20bc87353b1931a245c3b591f4a567329c6609151255633a49598cfd256e) (ReplayFast.packedGroup 6 0x3df67be897caf3714fc2c785eeaf3325fc238893d287e4774a28931b2ce2228429e86b122215e5e24b849b1e9d5e56a4391d70a7e444e7558f4eadb325fc88896d922255e4e95b8d11257e349cabd97919afe35c485a93aeaf1f402cac4578da0be3f82bc5cd232af655a4a968d751b0a36046c98d9127e745947de93f2a35754b46ba8d851b02364c6c8916523555e2635886a12499501ea038fbea41b482c4d5920c9fbf3f7cb5d56cbad965902af1d5e32d7558666699618af0f261429a88631e02495abaac48f0cd65d52bc2d27924ad50ce8d18c08a19f260c5ce93f91f355d365978b2d2e9a4f328d5ce8b1f7a42548d58fdb219e3fb2ba1ce932e8557162c695eb2b89449e4c2912728664962bc1d32726ba3d4abc0c9ff1f915dfea3d8f52ae534644b944f899ec23e22bbed44920115dee4c0974512425ddabbccf632bf55dde908927910c95dd64c3914923be026c7c84f278d5e3c9c4505773ab6a4262bb8c8a90d5e2282b72d36b1cba5b92998d331225152ce7518e9d1d4252ca8cbcbff180252e40be817b232d5dbe724921ca31b19ac8c6571b82725c6abb6d3df1b095dae0ce819aaed324aca24576782aa42eab8cc58f2e315d9620e94deadeb5bd4923576393062e749fc9280ae932e244c08983173a4fe4ba45761930e418c8ba54e9a9d25862bafc987013e45d2baec03f12f95d6e65d97509e3b531cb02572799664644b935747a0be5d1a793cf271e395d666119662aeaf36344568d8eaeab16343259240a2135ba48889108aea72ee4b5d568984d25a22ba0c44d2e815d466689618ae9f0134a97574d9ec257eaba5c8092a563eb27d1cfa326355d26948905eae8f2f847cc57459f0a01343875743892e54c2ba0c59128f15cfe11f9212a74320649d0573d8b46428ab9dc53d115614d42fd9224ae73417c5f04fb9a2320a6435d8fb8ae6f25fc58d94a924f95cd682f8fe4ae670934b98d03122395b6e23296daae5f46ac867572d995232eab95cfe524f53dc64898f70ae5334145fb93f11846598ca638bf318124abc65f8c1f19aa3fa4b5a8ca7256a5c9e65d92eea30f2f848c357259ec6454a8c3cbeb2a8e2fcc8c3511d85460a7c0ee911cae47307c7f4572183c60a62b8fcb0512fa25fc58d94a9250d45aeabd92c52a5a36146c9916529114a16942916aa75f4b14a9693af29954e8680c93a0ae3b103c388528d99f634348cf928d1a455c6e0d4920eae3314fcab95717abd63d3cb8ac41f1f195b4692c92572b6a5b42890d121224d5c4e2989262ae2324a44505143a2863d3296acf4f2b5711b4ad55167a2ce3e6c96a91a5193d5c3e96992d4ae1b163c2c88f4eae171a844375159930a24848ac570992fe20cc23891dca8271aaca0956f7adc65bdab83c41d26f61cf2801c26320055c163519124ae0724a44cc5701a2ee4522b7fd6ff1309578613195e0adff2484b7ec5372a955bee248897eadd72854b7555dd930a115480492471d725772b7cc82f0ffd5bdeb7596e8adeb3ae480956f388aa3f1e4908fc6ade33e4492e52e38d364b8a9c4c45527115bbe41b882721955b9605996e4a7e73a2c8d593f2addb20d48f856eb9d3a3a84b6b56e9a87e5102b73ce9d28815b9605891c2adc73a6c74f96d6a147112c8514f718d463dc2b70d5b523c15b7e74d8e9f0a6a528ab6ec6a12d453c7678e9640adb73a8474f911123b227dca1f56d994024762b6bd31b11424404357853d1ea5450629e9100a7434e842079140a25f197c32b8998aacf559c86e8415238544ae29f912b225e3d3c88896d5883e537ab15d62b1ea5390e7218986ada7459c96a56d1a4f2482ab67c49b0812491aa10d01928415b3623590bead974d7473f56418e8227dc3a256c79242510ab64c40f1ea5455e20a94f49c8706740d891e0ac87107c9a953cb8b22428a869c76710521ffa946d0eb19dd3e062fe85fb278e1d547a956ad8baa174444b53f3a12a433c9f951439ff6450a94ad295219d4ace40587672d67124441587feab371d9c415959aac0b5814b5992b2a38b58148e296ad1f013e66b0296b31f3151f6b59947ca4ef5acc93b52efac0a5acc9775497ad5a4714a4b54cbad66532a96ad60525a94a0e8e296ad25054ad6b0292b4a1c358148704fdda38a3f728b3d1c52d5a459a943d1c52d5a4a1a940d1c52d5a4a02b03d6052d5a4714b03928ca51747149455285a38a5ab49424fcda38a5ab47e64fd5a38a3f527e9d1c51fa5417eb56905ea4fb5ab48e2927ca53f5ab494f529dad5a4a745e98be8a5135814b5691c52c0e4a2284ad6b32129433eb5990ceac335814673517fad5a2f42b5dd6ad179d5ad6b028ce8ad87206420a9246a71320649c4562b8d5e4cdc4fb8740ad7b44248ee56b9906610749dd50b390665b0620f873aa0471ae44505127a24e408c83356bf931a496c4e391e2a0d3123c88884d09ff33fe483453a98bf64ea28cac97f091e20cc9c594409f375ab4b0291c51f364b54aae9194a9135acc94b9488ad8b063cb6296bf2d821b74859898aad835afc04d8097031a063cb6089532d7226347fe9555131623241d091152d7a49744c4964b10121a8c96f90e92c5603cc4c156c1ad7e25fc04f809b012e06340c795b313165b04b61963510865ad2b61d5b3031e027cb5f898b031a025c04d897f2d825b0cad9818f013e))))) (q (q (q (ReplayFast.packedGroup 6 0x262c8039630afc35c8cbb9cbdf2a8d3fb67f6898aae572facb954fed840e58c284ad0951fd95dee109977aa85f406cb0a53cf90165bec869566f90165be2c05c45512f9493e75f924ea21745bc2cd925cb03360644c2582b8dba481ac03d80726355c564199798ad9314d44315077a0325e22bbdc9871f225d7a967c46b23ad56268d1927ea1d3598c95354e7aaea40629f5d3eb29ce43a2be1c6a313162354be189811012260c1ac86d124e2562496788492ef641dc4c289212aea25fc254882f2fce200c22996c92b065a1c314861f1daa5c52bbdc32b061e0c3442483590da21a8c46a89812ef64dac4c289212aea60ac2c695dd12fd5dee46a835906a62614bbd9625105e25fa967d58913161b4440486a32f8626044c28921259e41dc88582630b1a5b24c058213042a4c244219614a217260440486d120ee5894417897ea59f261449095891316260c1ac86d110121a8c46a97c313024b3c885858d12fe12a4417866b10064c9caef894b30160b1c16a97e7265a50d49ae95b50c8a24acb3793ceae2b514cb8a55dd905e19ac99397e6b057508c8b9812b28b1440e2549102ad932484368880908a6560c4bf8edf1daa3b84254882f23ba496430c8802acdf419cb3757e7a0325ffc99b580ba40e602c46493d520315ffe20e901ea2171b444c394232ebe056c0ae917712fe45bc9769327105e481ca1088c927a94b3e4c588d513060d641a989852b125f0cbbd9625105e25fabbdd2710da220243518981130e06844bf9265105e5d043ff957d2c46129c8bb81252e32163c42393270aba5deca1092cf11864d74885895f1276256ac10cd231f7d56264be89852b122484c10898b13060d4c40486a311aa5f0cbff8849061a0c3caba96eb2fce12748de8f7d1dbe5b22bf3d6eb12fa11544908809130e55dcbf3982b22de5774a17917712fe20bcb7457ff92fa261422a89213042262c4c1835324e21b4440488d52f862604c1297ff2ee6192c2c68f7d296e3be4aa5840f1ea65f849d05773a4e21b444be98252ffe248435189872ee6056c0ae92ed240e60a4ad3981eb05b261cabb90f2b05725f484c897f2b6a4444bd957e190b25baabb9c97d08aa248440486a312fe5d04c14821305aa5dccbf09098b053481c46498092ff9609e45f88a510d9609610396aab0474a347df582192fa1b4440496f912fd607e49088c906864f549d0580ba40e5aacc05581d92524a82c0dd5bb197d413e84e83909f133e2479e5077930e068483b904f2ff1606622a864b1df1605e0d5964eb02b42748a14f299e52475ac09d0cb133222fc43455df92a220c4aef5811940617d2c07d32b29f23d3abefd2c12fbd603648997c6af4f25f4bd097a6b017232438b580991920d0c8a6580788a21efc3d45805a1c245fcbc94f9392fa103c7c990dcaee7261c7aa96cf1f225dcac01d31b300314bcaf657f9ab6e5fe2bffc45512422024351849b092e3d3c297858f1f8e495c25c913d0e295ff67a7932b0a5e2192b7cc4912df15fee88a89132aa95fe6a9f87feafef20bc80f56179f2206840cd54fba9f6585a931c58d2752498abfacfe128655fce0ab9010afe3056480857ef8d365412bf6d32b11415fae2c693a90b9548062949200afd3244cb0a57e7892225fabf2c2070146029484e96309fa325fc49996eb0cd65b8cb7450239262408a7f1cfe31fa152cea7a91eaadd75baca5957e3a8865ba2bf0cf4f2b6a163c7e357df9f7e5e42b5bc97f2d6e553ab44c3a52d115f76aa39722abf72cbcafd8b2cafb725f440c84091ef95f664f291e2ade726142cb864b2de55f5e7e99290afab32fcbe9ccd522fd58b6131962ca93f527c4c357d1809a0b8490e57cfa752495a969cb2f26ae2cb2b16c3a124b95866ba896192c5a4b4ca5c927aae5726145ea91a32e555f36ac190e3055a4c5abe5cc9f2f795f261288f75053d5f1e4219614af8b20a4b1257c393160f044c383bf2aa220247d684a912fd5f0649e86b92c4d5efe6898d26af7b45a48c89750af7736344568d8ea56b4f7ca3e4fd78a6a4892a01c98905ce500aaf8c97d2be22622b6dd6db12fd59d60ad8e1d2ce95d0e7469742ac871b4c24696429cb7386c70c8e5aa54f4a9c7eb5661acc23f5a954d2a725513f6eb3092a8a12b42547ed4fe3a12a3f8ab5ad6b525695ee6b5a8cfea2ff5ad467e4f879f0e45fa94dd29b22fd598e6129662ad772eecb5d512ba25625faab3d56712f95726ae4897cad5f5abc4be5109a21225fab3dc1ff2cf5585e3bf9616ab8b57144c356d1a2aa5b42b4bd69712fd594e98b9652ab87570c4c64f719ee226228c6d18d130d4b8e3b492e2ad9f5b3c4be56c3ad8625f2b07d60f1319432646490c8a17742ec4c657b7acf2262abdac34311921a8c84b55759d3e55d2baad755130d5d063ba9740ae33211cb8c53cb88924f2a9c4d38913115ece804897cacdb1b5cb3654d18da65342a57d4af130556b6ad6897ea19b1684423853f21993ebe8c48faea51b4a34a0457b190125252bd7c75d0eb64f1abd6c53f2a2d5de65978b2d2ef24f32a8bc4712a2d5eae234979aaf5322ac29d9670af4f25f4820931b08a240227e3cfc713095e964bf866b23295e8e30a8998af43194c32390caa2d74afc693916aaf3f3054b91579d8b1a190a7f4cc0924fd5e26805931b2f123d4a941d2831fd1) (ReplayFast.packedGroup 6 0x260c7ad96552286499c3c492390556503c36891911f5634140f38d7f0d7632cc60a8d2f269253bc46a94751dd63d3c755897f105e4d8ac81d1cb078255844c3544da19645dc814520ba4f214dc905515b8b3653cc8f5915b29e953be4c490eb19e2534c94c929b173a2e94ba98be52e922f845fc9193253a4a94bac92a72562438495b8d9d291e35c464f90b5257e531c9628cbf19aa45fc6888d272af654b46c28d9322ca3a2c84a972f1f7a36446c08d752ad25024ba88cbb194e5fd4b9158ff92fa439c4bf5267930e2454be34fab8efe0a3ca8d922b12fa12747d551439c42386c70f91429cdf2454a7e588387822614ba5898906f60da41df955131065d2c4c49551077e0dc41bd82711cde0f044c281d124ce63fc4be807f0da240ec48a86a5130e166c4bf84a929de4c0ca3294cd053a1fec47c88ef21c62034402944d13064be4c8188d506465b44c1397e71ede5e8ac81c97f0952640c8c4866b23ad620e48a81d10d4a261c2cd86d112fe12a498190e7105e53344be87fb11f223bc40688052a520aac156898325f2609cc41866f265e5314a87905924f223249065883922a609c402880d130e166c9209029265e620ca62590d81da4c3aa7ec77f29f9642e4649204b21341644649204b10716d4c415907930e19143329240b20b19b48145267930e25fc25494ef28ca499c98b91b721c623bc4c192f906b2640c335986ab20748542a08e2f320319aca4358ffa1ce25fac7ec98306b2632ac7dc353291d5d2e1df87731eb60f044c39551130a245cba588532c2963e636895bcb1ef4de477d8f52ac432614490962125d54c86990898c9cab254c4c6955112a65afa7cbd35729bd58de3689636ac63262c1e09630b18363043ad8f96af5f261492c97af2bb5394e4be807f05c6031c91058f3930e418cc794e579cae394c14f4e599cb2395414f5033930e06848194eaf93123abc917587fa532260c5ce8ba530fd63d65ef8bf927e163ce4c381a123bd5bf64c286592df963c64be84551016404ac77c145130539b68c48e6cb1db49e4ada8f850ade470a93ed4d325322e94ba98be124fa50cc4c258eb860e0c149b5571bae362602c74cd9329134594a4458e78826231c2bd56c9930a3becb6458e590ee35fac71c98b06a60c0c8d658e192fe4c6c7d1841d239d637e4c5834f31bb0cf490158db869e480ac2bccb32b76615aac3c74f2b0d636636e8714b1af26044c18b8929924a6c9fc8b9d174a5d4c5f28bd517be2fe48c996632fea5d2458d8fd2ab134a04ac458d59066119c3dd520da41a2602b93cd052e4d634e30292e6b063327cc185489a52e522494a89591fc5623623191daa68326243ba9340a6531ad4994540f975e2ec44c1940f311958ee4c689312c756346ae882a72a35633e818951ab19b0a7c812873ab19704ec02a8e2eb1931ae4419873ab18f261448a9256b10745f4c4158c58db254aac61c56b0ad21c3ac60d3c70eba3e5ac5fc4a92f394c861d19042b0bf4d24c2f524592fa20642099244a117422c99057b18da25ec2c5ed1072cad62ee2c49236af8b1d9cbe251b185ee0e7c8d84e6d9cda3ddac40d17731015e76335979cb1731a84b4e58b7a6b649b2c06c773301962d687092b6b1674d5c91458b181a248a2c57c77321895bb649c96eca3570c3c8d558ad81da3d42c55c767310962a64c289212c0145662269158b14f4ffcb178f52b14b14cc4559128a74f06c49d358a38ece20acc3257ef908a5fbac50c6dd101243dac4fc9212c014f769ee819ab13b14c4931589b8a7e5692c4cc45522b1526ea4d8f4eb12f03cca578e6d9cda485281bc98d0b36254c81b5601918e5802c4ac3c92405624e4c6859b122e6182c48d1cf1da23e8a8e9d1d51412474a77bcb2f165a141477b588f9032104c84b5593931a1694ac9588d828a3d42c45c141132d45ae6539151198245fc9558d112d6a4af48b55889aa3246fac43c82f2d4e3e0ac42c82b095246dac41cf6b13314b567ff92d4b10315047bb587fa81661f6a3f9752b0f736748b258799f423d4ac3bc5ed143e17bac3ac533115621a2c39d107270d61c688a8864b0df0e744cb4fa3914a229c7d1586d873a4722c35d18923ad61a649097fc9ca30e8c72858678c925a1c91f58659012441c3ff5179868645e2a05cfe728165aea7e5c66b1f954f6e29d93daa3570d64857528d9a0a4a3497095691f7e46aac31c2f305ad617e2cd864930bd4f663a793d8afeb2f545ef97f5130961868f38a4323c9617e91f8a0923d961766049662b0b717f489c58599142285444e4ee39dc62192bd6c93d2f595f56a6397d4b0af32fcc2058559d3614d4bf5585392fa103c2789242b0833414c2057db92fa1264bed5851af8214fc7ff584f92fe19acb744f1dacc63c72c26c53f231d612ea2491dcb093211c29f889eb06725f440c9832abbb1b442c695dcab2b26344a99594ad1b28d4b46577b842a5deac23ccd52d695c56b8a897eae3f5c7cc215845ab725b6ac21d27b23462612943c985250e468c93d53e1930e027c9f05841993e46446538cd52d6a5c9aba7d74f13015ca66598beb193e5ca2c1fc3c10ee62632c1ec8c9068660ee351870eb0731a8c38c5837a6364ceac05d5b50342602cb675835a22a510ac19d6cf1ef160c665991912e1d60be3a98f80b03f20642049096b053)) (q (ReplayFast.packedGroup 6 0x166c7ac995b2a56254c1699177036a4c5460a897f16361934bac882f1fa6531cba48cbf2fea3354b91917f194e344465d8d272ea250247df8f7b32c60c3c1838d9d1b8e5e42cb1d27324f2657ccb0c97f105e210c81498e12bd9657e99e90a5318d422e4a99047211565764a987731012440c4bf595b8d6a435a8afc2cf05aa1b749768087244640ec4bf8f5712a620bc25495bd131253548af897d130a203cb2b864b0f0e5b3c7ca8f4eb2b340c4b4c5957a6524c443be898904e60a7acaad06732a743ec80f59519a225d44bef588d888a62327fcd6f51ff1653e29495ecb29b210c48a9374a27f24fc89f594ba22a4b7aca4d86113195f7e6b897deb28f2614b438e4b23d565164be86512de948fe4c386490b1a48faca1d16f127e23c492e5603930a14dcb0886592c0565067b090f8acb7243cb2d593fa8a23d4abefcd0525c25024bef593d8dba499aa99c97d118e3e84a999875222164ee97595c0b0cf261c9a49866b2732614a27852f1f9d444e7759112b26f1be480c86f3251d3dfe3529252a7ef346c9fb8f7eb1df2c1c4be8b1b12fe417ca4b8baf17624ffcc779778b26b25fc8888f5308ce4752c99c59b122a47cac98c985122a510a8d3d1a7130964be8c4902cb25b27cc38951a7889e469ac56c98306b206d4717918100aa62b271fd1811c7e3dda8e5c4a9105e3e0a8e6d1cd1436472ac95c64b2486404c2079929889e4c6ac93c2ab245964962a08f76ae9f26041a1974eb247409417991b6b24314dc48a8f22a957261c4a9859b2a4e619aac9c98d12a61dfcac98a41295547d648a91f4b23f262c187917ab23b26142cd89850a6e19247e75585ab0a3d32c8dc84922f5646603d9226aa13254ca8454f1a07653c2c8bc66b11a6577ac8ac48f322a101c8ae5915a8b25a9c3c39716b22714dc48a886ab22328842ec9136b21f25644c357a38dba5be2b68d3c70b1a4c92a77cd931b0a54b4abd8faba1d6349a8acd1591309499e46492069c97445448a96beb2130c3418783832ec159568df910ca82f3a447468e8f282d4a3649f893524b9541634c9504a89b25f4407938cac7b45bc0aa901c9cf31aec35c829cb11326342c989332039450e81d922ca86750cc4c25193a4fa5c8aa2cd6a7299938ce1e089871c66261448a97c6a75b40eca4091eaa9ff166ca7f53fba7f640c2719c3c1130e38cc4c087870f124d2447588fb11f255444c295270c92411c9d6852b2b4a173489b4e33930a38cca2c86a50782261c2cd83bf2aa225fc2549303105e1b448db8ec90ff623e44759519100a20343c386d1105e609c99794c510da4db42978705203e411c7559716aa3319bc81458ff8a6e5702c81c07925f154263b991c09c67260c71994590d4a0f044c3837b06d230541df8d2f07660ee44f3955127f25424c818d0531fe1dcc47c87870f1223ac4c48cf121d625fc58d84a91fa62e7494c8f87174a4a74ba98be5254a546436e832904021fec6ce8c9f1022203c40688051fb62c1c82e95b50c925d245f08bf923265d64a639143230e5c8c6539151198245fc9558d1121c24af4693957b1ef662248758d272af630549fc8fd325322e94ba991872e46329c4c391a317d62e24254859b26061a9473c931f241e35c402397572c7a54b481892c7289a22a47b78bd52e565d344398f9b2f7a4a32c44d22d00f601fcc44551992fe261ca8c965506b2481446495c10a5e441cc845519930e12a482e58ffaa120f041df955131fe25fa946cd7f2519450e1ac837b06e20df41d983b9237626fc8a1931705564c7ca8c9215237e08bc1198e4b1ee5450e0438085311146eec7e835922b65cc48188233262e46ec04391beacab26241a1804d29e639a69809402b213261c4bf84a906b2166c335918d240a642446495c10a5e3d3c7558ea926961c4ac7fc987095246dac81c3bf078225fca8a8986aa1320bc4bf544d826e432c48a963dabda21b4464920aa2b704dc8ad4e33878255444be975512fd38d62979046a91f0d64100948ea88f26243b99446a2b703b48c0590d93060d64c7e8983321a40c2ba5d3911ea550be81d9602a43301ec90c54598782261c1df955128b21dcc48b88091f5a12c4257942ea8b30f04aa894592eaa25faa2cd551077e0f041b4837b130651641948989130e166cba5897d2a364c04155951922b623ac71a9253207601ec7a68f551c66411ca79963d23d5456e36e94cd12fd38d636e8987102225fc254906ca8b351644bf9551077e0f044c38369095220bc71a898931a246da71ad75512f951661df945912fa439c4bf54599312260c1e089870b365d2c1bd8369077e0ecc1dc95512a364c7c15586d12a3225fc2549303105e53343fd88f911d62044406880524a640ec03d8f4d1eaa00fc82394591c6a14bc8ad95ed289a5422a2cc03f12fe20bc25486d128b250f4abc91891ea23d844bf901f203219ac76858838cd625faba5d551077e0f041dc83b306d20decba589853106261cc818329065a63fc417897eb1ff260c36e859b131243544be951b054e0aac98f98ff11f223ac73484a912fd39a63fd8811101a2014929903b22b626ac0238f51241647ac32486451cd257b4a269180b1ff53344bf59038782261cc8184a912fd640eaa883c1130e26142cd99032aa2279c1df83c1130e0da41bd974b130a620cc7f951b1312) (q (ReplayFast.packedGroup 6 0x24544c252e992fe5e1c3bf882913163c143fa8e571d56261c4c18949129a0f2449892e91d56261c1e486b910523d5410997a11c8a537c23887bb23ae3b7c8bb901925ce567c9a352e9a5d247d2ae9d4292ba6176c88051f5926211c48eb9177209a47d44c253478a7a17ba8fac8d5249243fc1c191f49caf1b6c4148e57083e25fa72bce571f1a4d1c4be8981284645dc4bf847128a53c169748e6f13095e8636d820d0e86107c4bf578792a61dfc498884329fe2612a84c559268d5f664c697d92235579e2a080f70bd560e640c8413118e60e2bd3c93f074214fc880574392fa127440c97430df23df44c257438e961d3c4be9861093a1a8cba1894b2f4e579c43689211309579e4be95e72a1226343bb825127122612af3c84710925d0c4ac93110d4625f4a8486d1093a2064af397db1309579e7a78f790896168caf390f70e3e1c6c4c68461203214f479c925b222a5e1a79cc93f0742589aba1c97d0da25d0c79c932b2fb6261279cc74b12fa618424e874f23ee5e9c8e086a30e9a1b4479c97a110da24643ca90672f6660cc7828ee51dce190ac30c49d12a220b4a6e57a18c8e194c3a586a32f4261848334f4993024d248fc4f398d4625f440c8f3910ca44a448e97a71e92604a71dcca92e4d604ec0990fb12a21feaa56c98b042252b28fbc819123a230c32991f6a47f262c1a983032411618648c886ca62b166c32593149ff326244be849d1016192c22a8ff923793f064698fc0a9e720bcc7c4e3d840e59e2720d18927653ebe8c494630e753f0641b8f6ea91b260c1a9948c9f7311247a7592db25a1c5ac37c39930dd476e223845f23b544660ab8159237d395e3699352ac2b3a8474f95fb12fd5a16209865109a1486e90d830f07060c3471996851092244c3b99614ad0b5a144c3521b9302627c4c2550b90ea21c482b5125a032407a8e9cedf1daa474ab00d2230a7e19ac8c75157922a210cb1e4e25ab6a192c84c4f879f0e2ebc94d94c917122e1c4e18bb0a4fb262412a878aab1356244c252839f9a4a0a804d00912f93f367e6927cb1a31dccc6851939f9a464ac4bd8971305602e404980ab0ab3a8cc2a57e98ee65fa2bf2c9b92fc9498e9318984a9e3263412c83bf24b95206a4094f0b1a73d24c6958fbb1f6262ac65d8cb13054ca642293289c472114a825895b12a262a8d5d1ab1315628610698a0af631d9cbd84fcb9f9625fab3cd679131545e61009178b02f0ba4c0b57d1afa225f2aefc66f2bbd5fc6bf8898cafe75fcc4c6562dac5a2632bfcc09f2ff16096c12898aa1632634858925c9c7f26348f98a3b23c947368e68986a0cb41944c6548fa91e262ac08d8110be5474e8e9897ea77f083c9df55ab8eda56aab3ace192ce94fde9fb8d18a3d347a44c655bd877e262a714ce2d1c52503acabd9571315457e3c49396aacf260c117822d03ba4be490a5013a02656d4ab3595793060b4c16a8213042a391410682150426260c16482d3059e0b5436e995722be05a4ade5957931a4c241d2935f10920c9c195909d0606446c0439223222a655c81d8e3f1c4638944bf898522ae53544c492df1012580435187671302449414f813b008e542c90d4e3f931a0e9488d8985010e488c81d8f57074a38fc81d911513062024b0086a304ee260489292df0f5a395c88c8fb925f207c47178fc11f5d38fe4c494d512fa203c32596cf1e9e5a1c71f4e45930e4f9ca0a521ba9ea57b28abcf5d12fa415499f880f0c96260498d90610276455caf64e3f8a5e3fdaaded15f130a45bc4a98983058e0b54ade897f095238fc98a921b1c8a390471e94f3064a38ba71fc2150426457c9f389832b7a254c4bf84a922de261448a935f1c7e0c94c308789247e260409d90731c7653cc82e55bd92fe457c0b689530dba12a441795bd22be0b3c164935f130a64448b78989206224540b58953053e1dfc49a91e6b223083410a821322be4f9cc888981130a4d7c8b789530dba25fc254930302c620bc48a898312a6456c8da88d523121cfca8c884330c2409c3ee953720cd644610a821322be261432493e726be45bc4a9991125da3d5ca938915118e14dc97591e51d4e1fc4846523f92a61e1c3f89349247d64464c2853722be45bc10a821327ce254c4c295271eb2411c324935f122a64448f3515f92a6457c4c2859b1cdd4dbe833901eaa07540c98a5963922a26128afd15f1eb2081c36e89850b362454cb1991d0c9214dc463913726de260c8af8f59041a656ca9589850b36254ccb18649262a245429b86dd059e0b24cae8989275a231c07882c705a6210ccb2832b061e38fc8ad958f10ca40c472f536fa6de1f74823840b20a54dbe4218649122a14dc4a9991129fd397e352965cb2c7261448a859b0dba0b3c164820d22be254c169898132c6210ccb2830f126647cacb2c983108624542cd8f5924e649e4af688a51152229ccb287e5208e397c4bf866f083e199c80f99550e9e1934c7b596590862454b0a4e5f922a3d644c1995b2a5603c493c8e5f108657b44559965108624542cd89530d7621d4a7f901d208e4dbc20f897eb2cb659446a9181020e4822cb2d2790b361d14caf9018b2c7341436e8983041a081c8af995d131243ac6788cb323222f5494f8b9d13024fe47c38be3254a327c5c494c9174a5d4cc7a92a92562438495b8985122a) (ReplayFast.packedGroup 6 0x51448719467262e5032b95d3f916362f544c28e332f3a1dcc4c490eb19e21dfc68288eb11f223bc51e95d1182e45d472199b722925d7cb91972b17d606e46978ca72f7a468c7ba92bf22a25ee4a04951b2cba3444ab48fab072602bc6ba957b25a62c1ca968f9b1b0e4b5c964975725b6364c96e8d9122da3a2c84a972f1b3a3ef2a06c6bb23654c7689b9279263a5034919512d947a44b4b14861b0c4650e47688eab1d6e64e4823512da2ea5d7cadb87faaeff444c20e977eab53056c0ae9815237e015cad451c7a38e260a756c6a51306471e3c4834311d6232447c88651dca441c8238ea90e1e1f544068805130a41648e387131d563ab49ca912d0c463b42896c8eb11f223bc47d99b712fe537c7608f53225a13e433990ca9da33b448e7985f9d823d4abcec9850ee62624bce898130be38cc4c54e699cd2483ac2fd8170682262abced79d147a1e243c3897f30be23ac47c88ef1306262ccdb8b1b1fa64a6494d929d0f121e1c47d88f932f214acc3f8be5254a468c5f58bf7181a5e7460b9759254e2e747ac8e8f147a25fcc2f877313120e5417483b52496232c8758cf10efe341447595d106820cfc5c38c9f1ae263fcc9099132522531c35292311fd6634481d807b281e5d3492b9603207e2f5482f85fd160e4a0cb958f3d115a3e6c65397bd255e363467d92d722a25ee4a0490e11a263eac86f92b91f7e4b049ef8d75258e361c6c98d9d22ca3a2c84a972f1f7a36446c092dd1afe4714b2a8cb2b2f35e7460b8b1b1fa64a6494d929d147a1e243c3897f30be1dcc4c4839505d20ed492588cb21d633c43bf8d0511d623e447788fb2ba2262c8238341067e3d545c38c9f1ae263fcc909913281614dc3528be513062e749188feb31a24a94948903b00f6503c8d1974d1fb6417c92b8bd523d64274bfa8f0131ea1964b319723160e531c65392811982454493d92ab2d6a45fcbde92b71a2250249708fbf258254b4cdb8beb0bfa3e6c79e88ad25ae363486f92c71b3a35d46c38d9322ca3a2c84a972f1f7a36446c092dd1afe47141d0939f1966082ccbc59b7ac7a5932bceca3d0f121e1c4bf93490c9212a4bce59b58a6e3d22a55c7870f12261c9a494aab36738cc91f59b18d4a4c6c4218866b35f5574ba859ad97aa3f84cd5d4d32e91617ec2f8986b3531b7410394ccb1d3361496398e8b34f2e747c3987f17ca5ac45f094a52e91669650b91fcb3471cec7978742a2d7262467890eb22d566861e09551130e12a49aa599fa8b6667688387fab3374cbcc005999883e38d2ccbc5e5220166564bf88331f9543461d090d0a8570824a1559938be63b4c2f5599192fe12a44178ed0b28717d4ca185eca48b25f49c1865908aa2814922558f931a210cac7598f9d1a441ca8451b1836e0d548d85701b2025c04a43598d931646fc9bf598b88a648f2cc4c0ab014e494acc3c4690f7e1eeacc2d32726ba39fcb155983abba19ac9ae5981931646fc857597f81360104abc597d930646044d69072b2f725fc238882b0cd612a48ee59799f220e42c36c3bb30d965de3bf91e8b2eb0554bb9c98517aa5dca925c1a5249565ce7a786b324a165c68b7859b201d65be4c583bf061e081c903596d924217fc3e588b91ed565ae0f09969854e0a72cb3c86d1192480ab2bc82f0da2595a829c8c911aa482272fc6a524a165964648eecb2bb24fc49a90b0a7cb216c9f2595b930a2f548b0508d9f6e388a753d3a9130945865f591a322c1479612891e4aa333ffcbc7515ba1c6521ac88c6dd21f9638e46498e2b027231cc7f4ee79ec64be2ae9d5d31319514e1a19007286d53b65138714a84718b431886352846055425884af130a263497589152b1e4074a7685e72ae5508ea11862d0c6218d44c284af131a12c497589152b1e4074a7685e72ae5508ead983c125ea5bec4be51f5869e0d5c4cb54b7930a113ca5b53478e9e407aacfd23f2412235444b4e45a22a57b2ae9c3030782084c10a8f912c5958a6254897ea2af367491f9790a7f74fec916541d931a5744126941d13113cee4398d7ea7c71d3c9f153e7901260ea84fc259077e392a87fc98b041a443272bc6330c5638fac6ac40308363e32b11d8a922f22602a65c985122a6222a77ccf91a264af495f92c529de532a91bcfa32196160c91b55c792fe45dc23891d6a3d324c48f48a1d23dd5e1e2a095529e0b3c14bc389870db61ae441489310efe3d547488e8d1d1e25fcae3945b21ce588c20f894d129225544be88051316635472b88d511a2260c87f909f12fe08dc10593e708e21eec8eb91770cd262048a4899922de3cec2f7509f8e86406484f91572c51395e4bf841f0d721d1c37686f320321ae449888431cad4ba6ab497a1a1d6348a84fc97f0a7a427a87fc8d111aa20a4498924921fe5e828abd15713095e864bf847123ae45dc3349149133245bc1c1890b2039427e84f847123ae17bc8bb916f22914f9e4c393e72c51395e45588a31de221a2c6ad8d512fd3c16bc386db10521dfc4c58f050fea395c4bf841f0d721cec10687470e921d3c4c383c9126225fcbd08e9f25d2480c464994d13095e867a998d5b1aa119c76f91d4a5d31cec1ac89829caf3c143fa8949129a5e1c4c3882913160f244988f5511aa395c75592e905aa027c051924921fe4274ae597a112fa24c4ae957a1a03a)))) (q (q (ReplayFast.packedGroup 6 0x52341a99707241223249e780a325da530493c9513020e408e4c0841323f94f3e41490d4a01f398c0c7818d201e59c44c48983273e1b7416693cea9f7063c73194fb11563a7c74d89311086529c8118ef120a6528aa7dd4fb0d7222ac731818f031a260c8e382d505a21b449e0897f24924974859893f2fd9471e41494fb1156398c0c7818d2b66471c29a8984a38f471c29d90810c5e66728e3c98d10521ae48e386dd279e2624858893f2c66226c46a9053108e4cac8bd999d0812203c31990bd1f19471e4c686b924ce49244359633108e42c4b5393cf131153ee74a94fb0d7222ac731818f031a260c8e392fd1e5e49e4498884320c9471e0528e63031e06348e3893f12624974806898ca38f398c0c7898b1eae4bb492486b911560634450884320062632a7dd4fb131a398c0c7818d0316061441487810da2203c801957c9e5f3cbc8e38e63031a26340c783a52161471e4c486d1279d419643590531141505e859932a9e5f398c0c6818f20062632921d32b2bd950663359418ace326341d190b0aaa726142cd9136a40314ec9005707827e16044c0508d9e9e441c84658bd91421504ab94e578d3e3d4a731c9851cc6262aab9d18911aa3dda71cc86d142621a2b1dc7fb14721fe2731ce630b3626342cc85970c5e56cc187830d2aee418c4bf897d10566676407999c9cc7398c4be809b012e262c84e963a9cc756cc7318e390c6625fc41594dc9c73262cb1d830f061a25fc79590630606398c71c8849031e56ccab9880f1cad55ceab998bd2e0e25fc4158627271625444a5864b0fb63edc3f4955311aa6384b385553a406554c464939908124c6cb5992430e2259c448d8f2f28915c1e4bf9707101e505ab83cf4f0d6e53e2c5ed5731e5620acc5e969f1f6d554e4c592032f6e535c2038980ac772124b1d4e5792fe20ac2a0818b2b66395c46a8f7723123f2a72bc98b2b6625fc41585411cae46247e54e57861e0c34831864b2b6625fc9bb882b03161ae472b931b2aa65c1a72bc30310926162731c849014a028cb1d909d13155ace46493749ce711b49cb4e3993160cac71c8849031656cc739963b213a025c4bf882b0dba203c99f944d2d661fec98d86330c4e252c4a88e6323126494b218fb69cc725fc415966d239e41fc7db87ab0f6255cc297853b2bda5b6448d8f9f0eba5122c92d9252ae539ce1958e391ce61b74424818b2b66028cabb909d1eb2398c4c68f77122a24c48c48e5720ca4d4c83a580599aa601292cc22924515cce1799732a0f7104c83d55f7927e57da852c98920623aba78ed95b1e3964569a499149deb113cbd94f2791aa4822aedc44f1ea547564c093491f87231c29b9498ae4b4624a574e2b9c564ffcb92940eb2c3051c4cb4e358d6e226a79fc449248d3c1e80d91e89e5711249c2506d8da241b29acc41323f15dfe4a9877312fa202c3689102a84708044c18359215d56aead58984abab1ae449c88d311416426236866b127a168c9f659b3918e218ab1ecb9d130625f458294a91f6545664c2864922b14ad6abd95691ef64ad2756c9851c661dcc4c488eb11f223bc47d87870f1228f4ae881a11d5a260cb1e99b306b24824901836d07060c3cc84830d237e418cb14862312fe01ec7b9819b246248b487186a526025754bca9827241617e441888230faa54dca6259b39d5a260ccd98ead130658f40d089851c6623e447788fb0f0e1e2451e94230c366424368977f11aa4822bbfc97f105e5b8cb75977f0e7e4d64adb809f29be3b443fd8f2b1e0e3b043398f3f1ea64ea48658edf2542419a9acc97f2b3a39faa11c9832c7a26147198773131223bc3c38789147a25fc417942311aa4d6490486dd1ce60e0c187990920c658a4311979521c649b484e92ed1eaa1fec4068843122a12a44a9859b264e543471a9960a84725fc47d88eb286a06844c288f911de1e1c3c496eb2efe1b4447c96eb12fe20bc47d88eb286a23bc39f94232b3a27fcadb8fc323aa3d4c76b95daa84725fca1a8e7f1309649e4c4807f324d54be7a892f9008e54bacdbca270e2158f67198773131223ac47c88ef11f658f496899b728464bd44bf861b0c465b1404d909d24123bb436888d51e4e20bc77a90a5267a496277ac97f1dea3d4c20e8ed10e7d3bd64c28e9b0a6a529c77a91369d5b2f5494f8b8929924a6c5f192a50686327c19e88c91d5a471c34f8b1b1fa6578cc7a92a912fe35c40d08e332f3a1dcc4c490eb19e21dfc68288eb11f223bc47d95d113062e74ba497f52cc6531cb9589831d5a471c34f897f130a38cc47588f911de23ec3c387890ee628f41b783832c7a05740ad92310da240ec99695a90c3666347ca95db208e10643a7882f203d56a6ad4882f2efe407c37690191cfe51ec8bb8eeb27c2667ab95d72b11920d0c34f897f1c6623ac47c88fb0dbe1bb4417912cae57332495790e1256e5cacb14861b0c4650e4b2e88f911d623ecb1488ef2d8a027c04d8097213a1b444bf8985147a20bc81487fb101a50342a0910110c24de4c70540d901a210c48a8fc10b3612a4417893331125034ccc8e9928a26384ccb5999a6ea6644ccc995ea81b2454b6f8843264e39fcc70994d10da1074352940d2bda49e4919540db02a407ab2ed2f503363b3c0dc81b11ea63dd4a8d965d06ce40ec3688f95208e3aac75487110faa) (q (ReplayFast.packedGroup 6 0x63cad9898b2e7a25f404f96c512fe4bf44a986d12a8e4824a6594d1219a575aa65c8c912fe027c4a995b320da204476491b721ae210c0c58981299623ac47d8ead1dc61bd4376971710ca14bc4c24ee38e86462420f95d7324a2612aa3c9531d9241b48db884311aa551c3a286f30dda532ca3a88eb1dc5532e42194ca9e3b25fc33596b6aa8f4574b53841f26c53ecea69929925364a745f292a517d62fdc9f892a9131233c48758395130a2f549698bdf1f66551c78e52fdab66062c0c6818f1ae2529cb9e897d0136027ca6996c51afe34bc97e993d11aa4cf44c6897f012e1b4493a93e30e8a19acc8b893f13c21d2c37b86fd0ff618bc319861d1296642299ecdc9131a4a6494d929d216a25fc6978d9d1966327c8c886d124ea4f8c3a2866b074a3ce45ce987f0e922fac29e8be517ee4cdcafd92a527e2119499e92a9264a4ac49f78beb1f0e2f945fb8c0d253a4a8c2c68bd717be2fcc6049663254e2c6cc2b972924fe30547f2862d1f665b6c583593d931a25fc85792090dba2324335993d231210747bb854124ea24fc0bb89e11f1e4cac44d931b08ca4cf4ca1593da03e1d24aaa911512fe19ac76891d7269611acc9e932b301e3d3c7879394a4eb42c492e89890eee589297ecdc925324a6c94e897f1b3a262c659841f0db64d8cc3f917b24122f9464f92a5232253444c0974917c25ac495492b125fa42d46b891872cc6656cc2b52fda5fa49d2b9ec98b031e0634ad9973d013625fc80790af2492421caa296c512fe56cc422986aaa8b5514ae7841f0db64d8aae7c18d031e421caaa91152e7a3d3c4c2864b2d0e112477c86d12b9d5516c9e88a91156613ac35c66b2bce6162851c7752145442632889852d0e14dc22491eaa10f5cf404f90d4a01f5cf404f86dd201e4354843500fae7a1b74ae75087831a063caaa9115013e56cc843964b201d421ebfc87f7098618bc996593d931a3d644238ffb2f4e4972ae7c97f013e063cad994dd0c4e50fcbf388d52b9d5cf60c7818b2b6625fc335943f2e7a64f4843973d2212262c0c7818d031661ac9cf83532a8a6144904508793021944ad9910912fe19aca1f898b031e06340c5939f06a61b74aa2920901e6421cb9288c9082649e43a191fd30924062c9ed28d1266210caf3924911361b742a0853d2ae64492c24d707230161460799850b0d756cc4bf866b2bce210c499818f031a062c946889b11aa4924793854130a25512af3c8a92bcd61468c0810724654bf607892fd020e4602b9ed5b3221225fc335943f031e06344c6826324ba5cf416a9248ae7b3ce429e86d12fcd5526801898caadb653427794faa21356cc0c6818f030a062c4bf898b0cd650fc88488d506a655b494695df131a4314a7282512a9226244a5880b2e7a6384abe9859108e5a9aab6c97f131623541a9928d2ada42c449f89850b1a660aab6d56d13114426ae790d529ba555431791152885579e45596e8a51b210c7e8556daaaa4454ab6880b13162614a2196f30c963fe47be91a90eea3de475295cf2d4e4d8aae7d17b215e482436e88c9101e4064a0f87431d621c429a3c41d268d65ee88a91e29fff4cacab84e63809204ec90751e9a3d22632a7dc64b1de9529ea53898929f65f12c50c98b31424432a7dd4a729f6398c0c7818d013e3ffc4be997b13125fecae74fffab6666547ff897f031a063c73194a713121dbc3b5925d251a579c335809f12fa0294a7d818b2b6655cc884841f1eb23ff4c2855e78a8205dca8b54a7ab6606340c78e631ffe6574a53818b12fe66548c489830cd611c4af38f7706a6262ac9fc80f2c254d669ac8980a94f529c0c6818f1cc665747ff818b2b66262c4bf866b08e2545cc9f9787105661aac9fd93f1ffe529c0c6818f1cc665744bf9517111222042a0866b08e217c44218a3f108e2114a7d818b2b665c2441999951dba3acc20f8f531e9e6124a9e95550f7644547908f25130a1d142dd993d10c564264c591e3130a4454a6b8f81240e4c74803593f92fe64fc0c6818f1cc665740c58fff294e20acc8486b911416426a8b85412b6655cc7e5593fa94e06340c78e6332ba3ffca7d95b3115225fc33584710be225fc238866b327d62f675b8744a94f529cc5e9908b2f725fc888997ab17b62f4a7d809f2f4a25f2c5ed5b312a61b447d454a7b21206340c78e6332ba1ab47508e9d031656cccca9189131640e4a538843115262f2a0bc8432ee152be4c58351295d56ae7508e9d26ea23247765909831a063c731898d074a42c2c24c41f1f6e55ccc2454af841a42ba806c64b296d51167a993a908d217dac9fd97b10563b74c9f4fff8b1a2612884c97f08e22624cca9109083e1a843de8fff2ff65112a7dd4fb0b1a2612a7dc18d29f6063c731900d131265744bf93ed8cd611c49f65835b06a478a806d00d2f8955b6317956d1f0540364c594fb031656cc4bf99952312107c80685a12aca3d6cabb94af0a7a6422806c4710cd624f49f6500fa3c638d688a89850b1a510ac84c8ab321224f49958e351e9d53eea7d897d12fe027ca8a94fb12fa027c731818f031a2634be28989074a42c2a7dd4fb201e44544c188ab2c6a1ae4731818f031a263449e91e304a22624be280a527820b34806897f24923d64ad588a12906505aa7dd4fb201f403c731818f031a062c4c1939f1316) (ReplayFast.packedGroup 6 0x3d4a8f7d48112a647bc4c489531d1a16c43c491831212445491851efa6924574b5398d5323a3d4a845ce8d0b621e24845890923de4454128904eb22b254cc8a548dac96210c8c388c732262612c7cd64b12a656ccc7c4fd1ac96461c77195b3013e062c4be897f108628ac4c586af13063f44335984f10f6225481c948d0a665c1c91291890bae475acacc24d32b15dfe84e93c0aadb55b44be56e79d325b9a8c3c9831302461c04f897f1dc628acb2586bb294e063c16882d505965a644c5977f1dc6461cb25809f12fa28ac42195b32b963f42bbfc6d12efe262415382ab260262b49f1926722b5461eb25918721aa25f2c02cc9f298e60128c3d1871315563633391dca30f592c49989531086461cb258ee31456210cb6289332dc625fc33589530d6a1abc4c095b30da23b24a6687fb130a204475697192bae5c5c20f94df332256328c3d9331309592eb25818d031e25f404d809f012e461c4c5898d074a427493a51879dc61ad4357964b29a6529c4be96c51afe25fc04f8097013626346b8818f031a56cc3359187219a262c84e95552e86524420f841d2aca3d3c2358ea72649524688a90cd12fe19ac8eb999108d64d247a794911ea626142c686492869461e3688b9d1f0e4a74c3f8be5254a2fac5fb93f12e92461cb3192a713021ad451586af130634144c58d9d131a4274aaa911512fe19ac85a898532b6163499395bb22d618cc30e9719286a3d4ca28841d08d660d4a6f516b8b1a263484e8d2f1b92472caad916b2b86327c49f9179330560d675c9716b1df4a44c7750d188aa1342b25d64b21a23b8c0c7818d2b661abc5159835109238d2c1acee30d5e592c0c7818d2b6660d4c274e3592fe19acc2796f7127e38d488d5835b06a16344c2564b931a098c12889892c965892b9bc97f0cd656ccaf350d193063b8c0c7818d10f6222c4c5898d06a6434418182512aaa26248649208ae871ca478e54db8da2536ac3cc2e7131220443b987fca3ef252c8fb515ba2b62612771cee3109225fcc3c898d13160c3c186957720c60614ad997432e6d5b9e74d96e6ae8725f4ba186d1307257944c25737ab66063ca538d051dc661e44c5898d061e0c3483195771a5e25f41818d7f12fe367485a88491ae25cdcc3c898d294e56cc0c78d051dc6262c187830d20c655dc1818849130a2c6c7e9929925364a74c3f8be5254a25fcb1e8be12d622624bfa9663254e43ac678897d29522c146978dc9173a260c6ce864b29ba18bc31996432a66262c1ac82012f0e480c4c0841329ad54cec0295bb2a6626045c493f917aa5622b9bcc9f29ba203c36897370c5e18ccb7c90550826231cae68ecb23725c5aa99c97d0c9614dc82a88c72a66112434c91b91e9d50ce49f9782ae6f2c6c7e99299253661fc5f2897f2c7a2f84b58929d254a4aa44c490eb19e225f4a548b051b922e744c1898117124fe4b9b94332cc6531cb028bd52b1157964be880b0c964cfc22a938d12424c6cb6195ed2d665792bc3d787131565466788d05193e46446538cd5197645fcca8543f9a225f7ac3cd879013e25f44c58ee32b9625fc424818f031656cc499866b287e3f047e895e711aa2344adf889b221e55cc29e94df23ae613c80c965b08d61a7ca419967041a1d0a8add33f3299451688894fab00b35c46599191197e4ac4c025879b0f23b8c04b89531092262c04d909d130a24cc8a2533d8dee1d12c3cd0d512f946e64be880f20aa4d2432891b90a5a3b5c900985330f15e1e1ac82012cf1422e4a9915d1d2a422ac9dc2012f6d61b642488d506262282adfc8490a820c6c44d4e85a87e62be98d9858b12362444bf573fa0620754b9f557da1a22632771cee3130562864c6898b21a21ddcc50573d931a0e848584ee39dc656ccb9e89890da23e0c4a9818d031e55546e4898d1dc65cf44c48809031656cc0c28f832afa18bcb2598af24ba62a47428980ae7b3b8cb9e818f031a56ccadf898b1b3a3bb49bf86d1130a61b44c085370c92231c4a990d71d921fec7a486ff081664eac36c98d1b925554858993d294e24fc1ca818b06b261b412889850402327c11a823704625e1c79c902f1d064c7c99e82a10c4e456aadfc18f031a56fc76795bf1dc65cf40c795b312a6435c8db898b26fe1b4410587fb1022203c4be906312fe3d64cb191bb2bad3b3e4c68dc92aaa42c44c2858d1d0b26141d0839d127e3a1488a8ee32e7a063c0c595b3030a262c6ce8eed26fe1b44a479965067a082c64f933d0c4e18744a5895126ba3b3ca75880f2afa51844c2818d20c625fc98e98c1325a1c4434f840f2f0551869cc93751ea61a7ca30914d325a3c5c76597aea9d7327cb9e818f32ca261488a8ee329d634bca538d051ae20634ad9897d160e418c4bf8b1b263a6304c3f9909216a35fc4048b9d1f65642638b87110d3e5e0c7588eb929bd4cf6a5383a1216a35fc1ce8e8529d634bc6828d71031e56cc7c187fb101e25f45838b1b30fe2e747d951bb930a254c42185a5126647cc33587892b564da4bc18ead272556feb9e818f031a64f4adf8915130956fe4c2818d031e64f44a988430b36551ca5395b3031a063cc9e89532b7e062c4c591bb26fd64f64c694e513c242c2771d3c12e79532e49f854102ee3e3a986c1e32619551e49f83a523e565f6076813732f94bf693c91c2ae7b))) (q (ReplayFast.packedGroup 6 0x1b7410387feaa57254ca95570592425c129f7c98b06a659e2bf4c8492fd13ece254895329e5633e4c48251319d64266829408af5f203c2098718a3db47b450691d0ade35bc44c657a199e2262496c97a0aa0f2614a7a9506a7d32454421994d1ea63c565139574a43325f49b59218a5c721149718f1527d13c5e9539804b17b62f439d5461909245eab7fc98508a65bfa7fac97d08264a3a7d2c58d0cd64c9aac8d3f9130543069ca93eaa3ff21e4b2056a3931a098c1df925aa9d71b443c39328aba3261492b91eb0c9a4482aacd5592ba2263270ece211c3238744c6909d2069658e8218e3306060e42b3ec93d2cf93b3e36e820d2032407c767996329d65a8acd2d9a523fd5a8eb51841d12fd5a8eaf6898313ae3d4c7d088c9247e263448a8984afb32454bec524d8d3e49343e682ad131153ae36e820d2032407ca7587312fce25faa75c6dd041a406480f94eb083a25faa75c20d0dba4064a75898306a6658c767901f231208544eb8f531ec61a7cb4e924d2d4626044649209060e0c6418a90c12b224be47d28f531ec61a7ca7586dd041a4064cb1969d1302260c80f918906a65a8c46489d72412430497c82152b220c5418c8307055a3fd4a30821513060d4c36e820d32c61a7cb5188c913ae4824ac8901f1eae48fc4c692e5130a14bc7a7841f12fd3e964c497890f9a3e94a30550f8a5a543c98ec6991e9d5186041829ca9d7284c4c259639116220c3a24ecf90f621cc3a2594f9156653a93bcd711aea51f44ac9276acb70af415b95e8a1db20bc8765605840e0efc19c51b992fa113c82a50dd93160efcc12559592fa12747be5037931a40dc5219594a9c70f24a71544ba896437299dc52f26753d264c08e911d1a231c2058f489d9724fc49890b0a12b3f8c1e69094a26b261432c9134addb234c33789512dd963a6a9698e8b1bb0d34c6e5533a0c6590e7a691bf007e55e2bd3d31b26565e9a872d0e52df158f6c7a9758abcb2f54c7a51c1879260fc8e0575d8c92192cbae8980a087446c4f39042a91f262cbc389e7291d5e8e10397a2a97f20bca5f4fb5901e3ed2c1cc78923b538d688a89152aa960d64c493892ff61a8c3b8914d2c9545ae8c3882f12fd656e351880927aa4faacbed97d1d4f0e941289730aacb65f44c14e639cc626028b0c97d10321a8c99c9853272a3d4aca0d94127ed53fe42194fea55f068c1da83452c9d4aae95592af2aba32faaf1cb1b1fa6578cba49160a92309441539466a4eb2f54c7a515ba7524c92ae5c2512ab24e22912c82f0d6a5a9c39d57219e9a3fecb90504f8d3e57facc0c98b06b26602948d4d325214b9e4c58343247d6156325845512426152718c20504125e7ac69c74d0e96634c71892e6a15317ec89e90a8a307084c10a979eb1ab262403f82b905c6489a7ccc645235d52eea5d8f98b22b127441494dcb09f613c4c4508ba03242a6b8e941ea91b5eb47db4fd193123de49c44e2d9c5a389cc678988ae2f1a7c4548e38ad9b5b34aee5587ab0e1d3c20799b69d5b3edcc9f592ba08264aab91c987182e65d4b9151fb8d6a57aabcfcf912f3e4c1cbb952cf974a5d4aaf5c97f2bd64b3c7a759699ef25892b31d7592cc665d460a4e759cea65a28b0c98517aa5fd4b91916102aa305282ccdc90706371ab9bc9891eea546a8ddc2052471400e1df9002ac6b23548574f1380f6488a932c77704c64992b9fce2d1c4e5cfaaebc155293d3bfe7798eff2201431e4be9111218d536e0d781b7132d47ce424884329c9487e7ba90310352032c90f5035931a0efc98390029f53189431387f6aa5754ac7d459afa2d266baba1c6a90d2a4942869c80b21a55b8e2978f78ad8b2fdc606584f931a0e841289260ac3332cc8c8975ab35f66bcb0c5671931a0554b38561fab6e1d9cb0f55b3acce2622b25d3412ff93b8e74689850c965a1c224853523d55a6617882a52d31461e8c3897d1dc61abcb2585a52b6664c4c2751879dc6461c35a8a2b0d5e592cc7c85a51266210cad9809f2d8a5b8c74997431d915b8e4bf866b2dc640d4b6b841d1da21b4480f5187ac9663e42d289331086260c771818f2b66262c1ac918712a647cc8c3964b2b66536a8f9c97d012e25fc8f990af33021b747ac8ec90fee575c789866b12a61694b1a91bb130a4da44c051f38136025cb1a909d23e5536e4a994daa30f260c4c58359230e1a94b258843013e0834c4a897d2e6e232482c8984ac1f5744128960ea30f461c4be964b0b4a3b8cad9897f0cd61abcc9896e8aeff5dfc4c551efa13a4dfa8c3d18731f225fc335964b013e60344a996c50b4a24cc4218ee32b661abc51586b52dc65d0c4c591ef1d921fdc3fd95d7130240d4408841f1ea647eca6f91f31d723ab4b8b590590221ff48488789333d46ee49988430b4a254c48486d10ff620448dd5187b1f2592cc06898912fe19acb6280970136169449988431dc61aecad98f590a7e418ccc9824f230e262cc829585121e40728c3d8f92c96027c499897f0cd6169429f999312a65b14ad986dd0ff62034c82c97f0cd66414c70910eb1f363e44c491871fa2592c4a988431dc6262c35a86af031e0634ad9948d10f221d445590a92116461cb258ee3291a21e485488751fa2254c35a884312fe64542d8878923f62422845c97d0136025c845895326924574b5398d5323a) (q (ReplayFast.packedGroup 6 0x64044c190fd0dba446439d918926e159c64c3967102ba056c2f7947b1f9242bcb2a86dd317a58ae89e962ab0a347ec421884930a247ec42490af108625fc4468887130a64044c588491d8d61464c3898b2ba642ba763c215042626341df93072a91619636d8e8d131a0e844c583c130ca26344c583c122de05740aa815b0bde26142fe85fb20321d14cc68982b0cb4974858962d2aaa55644c49115241245ec46493e730ca3b1c96f4ee1a5225cd276cced91dc248eacdac40b336960bec1793a8b34f48fc8bd88c9227a4f6635188090e2d3ebe41487810fed47ee4c5835313055dce4c2845512425bf2874c6dd040220a4c5e5669915615f4b3457f58826203c388505d930e12a482e58ef97e66172bb7ce4f2edd3f4e7e996bb173a5f5a9e7c09921395a36b468988ab233f9cb9c9591170d5a3635189212d1a4e22b1ed29f2c79544e7f08f1d254a6124a89597db2fa260ac92c84732495e9e74997a6b2eb183c76e8ee10c2a266487d9234a43f487c4be50a98bfa42a27eed4c11fb945fe66b917eaf73335cbdc56b599ae5ad2955ccd52f7156eeadd92aaa81756ec66054c7a98e4aaa771d4c719813e1e7c38be2a53b3e1c94e529ba5362f8a78ed29b17c93f8694d929ca92f525c7f04fe5a92e3f927f3d49717c1534ea698fe6a533534c94c4fd39fa63f9abd7c8c72f5d5d0eba18f4eb20b0b7cc825087a10e262a90cce1f24313c1e783898caa1f543caf652259d2e4892884ce8d22116316c628f1c9ff33fe44c25973ad4e65caac4d00713155956b2a898a9f9b3f34ac4577b93ae5deaa88d511130d6266c4c8984ae0b5c144c454e3841a538aca7c847329d6376c6e898aa38325648e05539aa72260a74ace951dc5400e801898cb27764ec4c55839894660e2aebd5d7130d64cec99898ca9f753ec4be5537923e54daa0ec263283938f671e898ab2ff080ccbf598f9d1e663acbbd97713195f96bf2898aad7b5af44bf5043931a0e940ac82692085518e8c49177239d5c968bb90e323b1512ea25897ca38f410c4c652af85ca4abab9fc1dd2e7d4bc623585a325e148064239200a6531b3c99457ef8ed25fbac3fd87f173a3e1ac3fd87f238e3054b928bd517bd5c96b928be52cc25ac4bac587f96363f4cc3f51c7a38e518c8c351c7a38e2e1c58d8fd3281665d4a64929b130218743198537118e4d649e78b9d31dd4f3eb9293cf2fea43a28e3c983238e2634cba948f0da225644c58343009a18cc313977302b60574c149007213a5c64186936725ee3d548c4946323f63ebabb9c1a103362c6c7e9929925364a745ea8be3254a06d4c2490e930fe5dcacbac97f130665d49ec91c7131a669ca69929925362facc28987f27e25dcc87459a782aa262c1e0908125e94f669ec94d3170e2e7494c929b28165c944c098ef279e5fd487451038da220247bc9102b2eb534cc3f8c1529a64a6494d972517ca5984bac8bd531e942064179186a7b34f6424e880f20da25fa9ecc98327b22e24a64929b131642044c081a1009a445c1a18207013e471c4c683c126462facc2898951712532494d81251fbe066ccba93f121d14f664c582072102471c4c683c127b2669c4659206b34f4f6458d8fd312fe104c84091c7131a262c1e08207101e192cc4f8537131209645ea99a7238e26344c593d921022f54103853716363f4c4bf83c10c961124c6b932b2c623d22cd3d9a70782192c42296311e9252648ea9687328e188cb1a94232d99669eb8b98d720d216648d057af8a6e4c6c351892110dd635e94c929b253a2f8c952898d313e262412c853730fe635cc7a94cf254e598c8f153d9a102471c4c6898b0782081c170809f313e262412c82d7118e212458d8fd312fe123c407864b13061b44b2b93d92f5e635ccd38449213a5a14a1e84ef1fb15ebe46385371f42104c3258f0f2f5e61d4be89018af5f1b54bd757d1889e41a2711c6d50efa388ac6bd349317d52563689494a10330548409755163a3f4c94c929b2e4a2f94b30975917aa63d2840d87f16363f4aa88c4992a21471e8e389152f8e42048e38953173a3e1c94e8bd517c64a942cd87f10f0e1e244bf8b1b0cd63f4c9b4987f31ae63d495351c7a38e61fc58d8fd2b34f2e747c3987f17ca5c9496898492ee643a2840c97f173a3e1c840895329a661fc5f297250952669c36890e7105e41b4a5f94cd230e1c243838787336a2f54c7a90e92fea0684be894812e9166d64c086493369669e5ce8f8730fe5c9460a99a72a25420684094d330fd420660b8b9d1f0e5c945f296612eb22f54c7a57ed90866222c7cc82f31f163bea6998eeb3572e747c38fdf2e4a3054b30975933564f3a8e3cc17173a3e1cb928be52cc25d645ea98f49de32f549d2563da54a58f2a89d7592cc158f6b1e9660a9833f4c94c53cf97ca2f84b5857a5ae82202c7bc96a72df150de1819436b0932fac8d196c4ae4b4a745f292a4a7e32f945fb93f0a61b093c986585197d64a7495192a523462f5c5f159a5b34a2602aa3c8432a8d573ebc09984a5034a04c21586b996632eca745545901e1274b1d50878686480a807d067133223443a25943895225fab6dd01929da422a79dcd7f1e7621ec3a255018e261c443529500a33f4b648cf5879a0ce43ec3a257d192fa0134be89879243949fe8bb81b526a943163b990c4ae53) (ReplayFast.packedGroup 6 0x1a649724f7190323dc2927c5f1310217baaefc3bf2d7558161a19604acef611caae96b4aa4b5f4c8bf955daaba32ea98fd97f1e99504e88394131e9d519eada86492131667e1d28263053d49f63b995592af9556e29b891f118a57fac3bc5f1310261da9acc981118e4d62b5dc98b25da43f2a69d4d32d762e74948569fac2a4a0292fd25f130956ceb9a9923973a5f5a92fd1a32cd54bf6ada92fcb297445448a911aa33324fc1d188a0ae173d4c98d970aab7b210cade898cb2031a7cb4e57fba06248b27c7c97f163652a49455959aea651fc7e94e2785e6389c0ee9958aefb5df44be4ecdae6a51fc7f25733827604dcb994e6bae9e39aca7b4ec592261dcca8652cda5f20abc15895e8ad9711bc9955671ace2438c4c58843131a22344438847108a21244bf945b2d96261c966932b1d8a3b342368f8f07425fec0f4990122324664aa8973d3296497ac80c843131a25fc8a792cd265659c47668845108e516c4c199012aa220bc8db5199a332648cad95901a1fa2632bfdc97f259a4cac8a79671108a211ca2d884310925fec4bf914f105e59c4966932b1d9a5b2c4c3990112fe453c417888b0dba260c421898d108a211ca2d9671259a4cac76687f72aa21ffc44196410742117c424825124b6261488a923f11925f9c37693d4b20358944c457fb930620bc4c68ecd13160d4c8db9551215d4b364bf888b108e220c966897f2d96261c4c1898b10862634bfd83b92aa20ecc8a79901108a211ca2d9671105e1b5cb4f8f832ab625f493e85591302667c194898921c6519c238996aa8cf26244c390e308e227fc1d081e928ce599c4c282ab263e08cc2c693b3248254947a8599f909221144238843131a59c48a7897f2d965fecaa88883111a262cc80945b130e3a34417999f0dae556c7c1880d100a5a7c8db83b90766221c51f96770ab23aac4c0990b240a0cf4aef5677ab8a2612966c82f2d8165ae1d0996aa4fb57144c255df931225f44c3897f21c6263423889ff08ca577ca6f927d07421e3c98b8985259a0aa4c86858d320e59dc2f985133182493c9e357fb92fe20bc4bf97fb1316220c423888b2d822124421898d2d96261cc809459040259c487186d708e262842ac8ea91302260c91f833d06826594c4b93e713116286441884711165b0442488432ce22114a2d8e21131a1b5c44696cb130e3d54443939332ca62849838985130e27fc2c685f323a25e0c2dc85b5209d6286b9e98a113115fee4bf898b320259c44248471215e21244218883111a59c44bf96cb130e222c4c59901108e5b04bfd917b0dae387c7aa8e8d108a516c871898d110e28fc1d08ffb1ffa07a4984925b262e26148b78e4f053266d417c823313fe577c4c1935d0be648fccb28e87067a49fc7558ea927664f9c4c4921f2262453478f924ca4ff1b5c4c39393231a5e0c4a598c12499625e0f483a104a2599c98b82f90466625c7ba5459a1fa260ab60ce8d2d4e5b02bfdc8491106222c4c599011eaa3d3436b90af04165b02b65d6711316210c4c68887110628fc42483c12d9611acb3856cba6563d54c8096cb131a262c1e086dd273e260ab65c3a12d9626344c583c104a2099c7fd89891f225fec90488c90d465484b3a8982ad974974a7296f1105e45bc4c289ff08ca4d74b65820b2fcd5b2e9cf8982a29f262c8a78213042a083436e8843131a0efcb38888b110e220c424962d206a26148b7897f13fe5b2acdac981118e66d2c80c3531305453e4c58843131a0efc424939f1305548e92d8985222a14dca9154c3a98619448a7588793160f048578eed0422082c0898f9123c245ac0cd5561aac249028fdd1d71d564732b38c98b10862634b3883bf0782261c422884712fe516c4178d2f077255441d991fb1b92222c44688871106621c36e8f832ab61fdc3fd898517aa6404a2c8987130603dc58d94c1253626248758cf107422e744bf945b105e30546ce898b22ee553ca289189083e4854b438fb7263e49fc682898117123f7ccd593f9276604ecbeb98f517be5e348cb97592cd635c4add919121c24adc95f911d0dba1bdc1009640a23b327c653940b2fa63444693957b2a5a49dcab494092ea232ec65982352239516681c9189046e1ceac43c843131a262cb3883bf0782261c423897f2aa2621caac825128b226249348984b10f210c4c68849108e221c446897f2ce221144c583bf28b60f044c38983310e26241d09851238e0e4c88a8985320203dc41783b92aa20ecc8fd888b110628fc9028f9d2312107c20e9039242a4cacb43917724fe4c14a818e83260647748f889810abe56d4326864b263204342b1897d1ece394c966935725f21b4428981e11f5e3b7476f96991ed6403a7cec843131a211c4bf9671108a262ca2d83c1130e20bc33591d6b0a3262c421898d2ce20f044c3897f111a221c423884528b62614c8091fb12fe19ac9b891892a9d621e4c6898b077e0f044c39551310e49a44c25671a3f62124857897f2ce22114423985128b620bc36e8f9d2ab220243ff4f9d8dba210c4c68887111625fcb388845108e516c41791fb1316223444188492afa45bc4c28f9d2656619420f89870e764464c80567192fe20bc8fd8843131a222c4468887110621244c4973d22de2614b388843109226344c489852e7a25fc41791fb1316222c44688871106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231c29b90231d6a5c1caed869f11525c5cb958862abb7192caed9068b3931cac829992ca60b3a6c98259c7974a656299ece3d11aa4cf2ce2c93d26b9639e32598e6b3875c5cae4844f26e945167509144af5346242a09072ad9324f4b6494f89d8f23541ac8744b29f22ac29d994f2a324402cb0c80f0da2561c4c5909f24ce65849ba852f089e3e2ca7c8ea51d8d5c0e4c5977d23aa1b447ce87392e060d64a7c96952f525c5c8ca577d8efa4ca2a82c6d50efa5412b64c53f2201466682993baae3b3adcb8e54a782aa529c97a59c1893a64fc3be91d5322a252c737898d1312094441486d10d726184325898b101e523cce0919911aa0cac87487451c961d2437d86f122425b24aed8f8aa33339bc4c6898b0c9612744078f9d30c21ae43688829322a252cc9f877d23aa523cce0820504124c1c10c821b13120944c8f917b200e21244bf938b083e6384a7c852f2bda445448d994b24a6466481d807b11a25df2ce0c34326ce3cbcc5e87450df61bf43788e392636410422784d0b37f252c4a8880f093a64aac73d34931cd66f68c4813f1c5d66ee74d8e9f26e966e60aa9602aa7f166c4c6558992b20f249205139a75244e29cbd86d24053ce6b2895e90736446aa91ceeb24f54cd69bc8f52aeb71c8c39c975aa0033b9480097eaa9af11ac99253d3a08e2454be351dd9f3a16348ee8981291e192c8f6849d0c86254c4a589512312461ca1593d30da2535c2248f8b305e4cd49d453d3a30e09442c68849061a4f4c84e8f911d3e42fc9ae98af21c624fc73c922304e6471aa6bc2512d56403410296f1127e5b5c995841f12fd47768ee882f12fd47767ce858d0c961274321895304a25c6429b91dd129625449e9917b201a0d647a986af29ae1124a918f8b1e7260bc2e887450fd24e5aa6bcf9d0b1a192c8f6849d0c865c644a589512d4e1634325917b201a0d647a986af0e8a4f84c178ea5226a535c71a920702b60574ac453d38c962124b7594b71ea54776128858d0c964d74a1a913f109247747dcc64b2dd650e49d486b51f724952941c3a51312094424e8f9d0c9646248f68643238a06d40aa90d912a61f6c3f188d5238e49748c3991f229621240cd92830a6e14d49e9898112fe04ecb3c9377200e3d4c86d8f6300f23d428e2c3a51312094424e8f9d0c9647b4321815512a6471c92e95a1238a54fc8c351c590920e944c482510c9646248e289812856427404390db04e639e4a1c51c5909214dc9bc931b118e21aa941c251074a652c7fb905f20764d9c86d9006a0bf4de4b595603836a529c0cd4e6f8b36254c73758d1a3466172a8cc93f32953fae9b594d521394cf635c8829267a0efc7f590dcae071c9ca4799b69e833d04b815819ade66064a8c4feb9092192c103834326ce62f43a287490df61bf43788e3911564c6c227906912fd492e1069130b2f333c4be95139a2723d4ac9cd7512f715d5e40b874b0e2158ce24e89531c9d5a06b47981b1c62327acdbc80f1d4a66dcb4058698d4661a2805d00b2aea58cc9ea52c9a96e3e6e88a93749f5738e488a8f7eaeb73324bad5151900e4f1aa45d81b291541ae653906a9c575ce47158fe6a5ab107c96a5961a13e21ac79198f6b283346468d994105860aeccb05999ae725e32a06c53f2f81526e4c09349293559761c9911aa8734034c574eb59d6a3ac48fe575b99665d6a835d40b2a49544646385372a2241ac896d32b0d3221a2c33c8c7323a6532c49d81b195261acbe994eea9632634a5898929e7f104c79f9866a7c34caca5b98ae9dd72f54b9a54ef931233c4a7750c3a186485a7cad0472f8d649635c87b31f6e61b4c9255a9a0a64cda9acd3591301646e4c587390e660d64c8d9858ae572124725579d8bc61784b13518593160c0c8c253598a6e4d62c28c84930a14346aac88030ffe254c131898c9d673acc75890d0ac930d4cb245043931a410c84e8e54b1cf14dcc735065918e5fd2797c8492d5551d695c8d27257e55ec8ab5747982a5d1a85ec9531f5a42f43949474a17b254c3fd87f90e5e51d2b19c84932c96676aa694f8ae9326341d0830324b55f4629a95ecad9b262c0ab815906d6508e80396aab26726344219932a9335c6c0d58f74b1af5cbc6ce8fbca40b4d9c4f39204b0cb1734c3253f1995261acbef4ec79df2134476e96dab0cb173c9d486af2c4d477620f897e9cb3396497c55039d363a7c982cea327d13e76335897ea5fb26144908f8b22aa4bf492b5851af8645ea8bfc6cf25c9393e3bf8e4ea9873a3c74894c29d8b210c76254418ee624229a1c6af1cf24d0ca20548bafa6522c8bf58e99a224ae469392bf2af663a28cfd2d9233e34a47df92c131d1491e35a98bca45f48aca8d922f12fa40ec40f864b248d44761cc839324c166aec248bd731e944c64c58359215d487e4c5820d2355434632590d0a01b40344c254f99e9e3edc35b94f8a4ff0a6c4f082a0b09f44544908915309d41764a9905c9d0f4bb487e4e199c324c1c9395145a28a25f2830c97d2076392471290609c9f203ca4a4ffda2ee19ac8264e1fa34e5b5ab70d6e1234d429e4c289151f9e44dc8538f52a09f3a5c748904726515e863bb877324b9467e8cf97a0b12f204416d87feb14325fc41584a90cd657d2a2cd8a9277e2602a1fccf11a0a45a4bde917f287d5f6688a97d8a5cb) (ReplayFast.packedGroup 6 0x40bc976943d268661628eecc1523a24774463974730e9477664f898904a22e24af18ca7281650fcca8971f339232caba3c6992691672616f936b041a618a861d1871f22203c86155a7ab4e3d3a86ad0730302483ab7cc58d1f3a192cb7c895924820f044c556f98da2203cc92858d1f3a262c4bf841f13ee1074b7c8849265611ac992913d27521abc763917b2412232485456f992fe2e7494e99250da2203cb7c858d083e52346828d9d1f4a10748368d71216a3e7432590d51b9234bc8d19191131243ac6788d7f33925d1cce4897f083a64947d2931b173a1b4440796f90b1a107ca468d9d13ee41b46b890b51f3a262c32590d51b9234bc8d18beb232226241288cf11afe646c65994012bba62bc8ee90bf0a6a5cecb8386b50c6611acaf68baf2692305458d994b17123f7ca6097d72bc63c7493a951317aa5d6495897353036438493d8e3aae8f327cba38c9f17d6468c5ce929d254636747d28dc90b1a262412890eb19e23e7446a873926b24fe47788739193e2fac8d18b9d253a4a8c20e8fa52636462429a973b2e0e57b48178b1b32960624a608c15174a3f6ccc94ef1a116231c5c48fdf29923c74c248ef0ae8f5bacc5793a91ea61ccc35a93252e765c1c659846b175e2c6c7a794c131365c645c48fdf0c665f5c78e9746a8032624128841d336e0c3c7d2931b083e16347ce88d50e461cc49ac96790686086410d821f200e3d5ca009115329639249185401a88657b4a878f5329ea3d8c92692f900f2489ace4d92517d6468c4bf8b9d253a4a8c368880f2df2163420f948d1a0a10747d2931b1b3a3e7432590d51b9234bc4c4825121d633c449f935d1cfe5e0cb6b86af2e2e493446a87393392231cb4a935906c62e247ef93f929923c74c2494010e1608649175401993e4aa4c02985d17e65004b9c5993b00a5d4cbac8f1d24e93bc695498051de26172cdbc58d24b64454806944326ea3d4c82996eab39324fc9ae86d1101e2354391905322f66724a0f90a9336e1a64cc993250a7e11847a750d5a1aa1cd4368880f12a63ed484890bd2226190ac92c58d12fe27dc20f898b324a0efc9f0864b131209447ce86d132ae5cac42491f32656392c92492411d2a1fbc8ed97e6ae576494cab880f12fe2e7494e841d13ee52a44c583bf27c232cc32590b51ae20e948c8898904a243ac6788d7f1f3a4624b9593f9238a327c78a89531b3a3724aed8bd517123f7c7c398f5254a4aa495890e1300605540ac96632bc63054b47906b194e4ae465d99512ea23cac67c99611a26467c84e983126162c1458d9280b00733c48c893e1196625fc5ce929d131209444c59925077e3e741d289f7083a655c407972b1e2a254c5ea8f87254a471464f91892bb63f7cc7a92a9256243845ef8b891b9236749fc841f21d6652c8e38393072a600c12883bf074a652ccab864b036a63e4991819b33860674b4a91f505b251aac01cc152eb25a3cbe992b916365f5cbc6925f32a23caca7c938b30053c5636883bf0c9649040aa932332964cfcce188c9144e4d9caba97e6a38b262cc9283bf12fe203cb9593f932ae1b445ce841d29524f8465983a52322262412890eb19e23e748c4834326ce471478a89530c663674c12933d1b92576c60a830d1a0a2f545c48fdf16363e1cc7a8bdf2fae58f4bac978d2562497c870981b256e5f4c68897df2ea232ec6549281160a4c2cb72909d260e535278ad957077e0e94128864b24820554c7c9323329658fc99f99c31e2a50eab95c98904a25caac92c6d1324a2564847897eb24b16344c482510da2203c4bf90e520da252c20f9861074a192cc928849108a4cac725925d2d7e1124884994727ca3e2c4c0885922425b34c96592592fe2e744c482510da2203c8728bd51f0e37246ce841d20da34bc9f08cb3216a35c44c5919121d633c46bf8f9d0c964624b9595db17123f7cc7a8bdf324a18cc60a963d2eb24ac487090f52bc6606cbe992b929de4afcba89791197655ec6538d27193e34446828f2b338143d68c88cb3256243849fc82510da2203c8728bd51b922e746978d71074a43acca590f50da2203cb7c841d083e3caca828ead0f66444c297994f2ae24cd287acd05256e4afcbc8957b1a4e3444be990f5303564964c482510da2203c4bf90e517aa46247ce898b20da1074b9595db1fbe2f7c5ce8f8731ea2e249fc929d254a37246ce96f9083e34bc9f0864b21d633c48e881b502aa63e4a7292f5337e4a44c92978d31a234149418f16a1eb2c6cbeb9043af1a497aaedc80f0c960e944c482510826231cb8b95db1ec266ecc3a91151c96652c35286992086055491791d1260240c49a48e2f21ea1124195921720aa02bc05a9230ae571074325918913025cac20988c721b25c5caed9093214261d477e8f111f1611248ea53e193160e944c4825123121c9c396835927c20efc106880f12fe107c717972b2e6642bcb4a9787109264b434c96871e565c0a9f0c73727c22564a6e53e1901e192c4c583a5131209448c487390e660d644bf841f083a38bcb9593012c8a4f84aa69316aa7346242a09538aa333d4cbc195192ae950ce9ba97172866652a9accfa50c9626049ac8413118e14dc7558eb526364e1c43497170d324ea4a6b91d4a70f14dc32588492656518485784490dba4e1ca18885b2fd55cae32589810826)) (q (ReplayFast.packedGroup 6 0x438cb5e85052da146b685791ad1c6a084c4649375329a4caca788f572996442c7a653cf841a492c9e79862b00360047a75963a65e54dc86555a79f6e569aa95c17302ee3ddaa4ad6ed095252343358471127a5254cc1880d100a38f646896d09eff0c341878feaa70b3e942c6866b2865568ead193851ea640ec7bf98749fe704240868ff2aaa7262caa98e3d10121a8c368914f24fa589439091850e2d554e4c58e3d0da2262412897d90b1a55f4aa9952b131209441d0996307260e541a99189260259c491f92eb2c8a65ac98c52eb84a255f4bec89532a1a24cc975858d10e6660c4bf52ebabda14bc823841f12fd554e4c08649118e14dcc8e902b1d6a3d24a1a95532dc63d4c97585ff0bf21a7c7648863116e43ea98cc33d06a638bc98c92f902120434729530184a255f41818353074246240f490af046a0a8c14c93013106438cc928e2f209154ae71e92e513162624181973ca5cb1b44972952b2a39626ec4d94f8aa572134a954faf895e3eba8a7c8c9247d54762c6891512a65472a9ec46f2a7a16dc9274e3d9c7a260429b86491e92231c4c5914f268a1a8c49083032c5a4d0497588649c7b453c351898b06a638f491f88c9060642bc36e9345124258b43b993412c424bac40490c09d0f59c49ba56219d4a2024c1e5345a29e262c18193451302192446385371e9258b4b109050a29f262412c97d90b1a4d148a798f6a68b262c8c4830306a625f491f90af303e232436e8213268a453c4bf8e2f13160d4cc929189060658b412c97d90b1a19ac20e841f242a03cc743936b1eae49b4871918f20e223bc2fe93a92c8e4d3c9da58f79302192446385371d6a57b479198f6a68b25f416f8107021a04249a28ff2a21748cc0839214adc757b479198f6b03f085498552dfa31223547bb54b7adf2192c4c58353060616348c290fd247e1b7446494b71312115449086a3334e4b7c2e5981f2dc552de464880f0b1a192c12894b721ce25faa5bd749222a52dcb8ed44321155e3e3b3978ea127424c7a951f7a3ee5c7422a96f90c96262c181918510320e84131910b247e644446490a91f1566be93d99aea3ef1634b7c971d1316127422a918521fa48fc36e88c9313e1a8cb38892123ee260471c9809325a57fc453852f2a622544893571d93120944b7c864b1316461487e923f101e1b74464971d2ce252c49649748a9634034ca64e5d9cba59d2b7cc49d2df14ec64c6893127615be6b7c94b112fe107cbd288191d663e9498d958930aa3d4c357980f22055e96a58897f1f4a107cb7c88191d665e9498d9588a8273de4a0954b1adf23e74325898b29624704a9f9084a9635be422a8f9d0c9652c4b7c897f083e5edc9889686af6f5be44c5897f2f6e627c4c0841f23123ecc70e92e32a920c349b58ef902b2021c93696f31fa15526325892108aa55249af96f31f164c2c81a8f5b304a3d3c7699268a5c75be44c5897f10323accbdb8fb325c6627c4c0864b12421a8c13183a508aa5b0c8de8f7d26724c6cc1288492aea609c99996b3326e444446186e929663d8c3578f9f0f964934a2492f911a60214b2954b1931a166c48b897f083e254c32194b11dca47aa77cd09d25da4c2ac12d8252a924d7c77c92670da24e82971d2e32de64b52bdbd6f912fe107c4fb96f332d15626423933aa10b2564325908524823aac2cb8599220e54c2a9fc3bf2a7e5622bd3c1b5034245ac0aa819aadf35be44c689151086622294ec93333095be624e96f8b24b46242a09214adf33e74325858d2df264944ac83c524816496b7c99250b1a26241288f9d0c9625fc20f89f7083a3e9498d929d20323d4c34f86af249a5e9cbdb91d12f6e5e9c4bf841d324a3e9498d929d20323d4c357924d0d3e3d8c4c496f9083e27dc4c58251101e1b448cd93d71d8e64b44c088c92d2a46b410982150592212484e8f911eae652cb6495ed053e53d404192f8a3a349048e8898b0b1a1b44c078ec7325a3d64777852f2f5a5a5497695ed0592652c726829eaf6f64944bf8fa5083a4a747a986af20325be44c582072f6d5e9ec92897f1f4a107494e8f530d5e3e74b7c841f0c961634bd390d5336e25fc20e99251f4a4c6c94e90191ea61abc926869f1ec62624b7c89f704a24624c8150d5b01e49029acd3592dd5640e49f90191316262440786d121164f5c8cd8ec711922604b4a91ad042a0b1c1b195bf213a48b4c8190d4b36f64944bf8fa5083a4a7480c8f530d5e5be44c582072f6d4d66b8b88c926cd603e3f793cb301d5ede4fb858d1f3a203c3688ec72f6e4d6294ecf9d13126494b7c897f083e10747d2931b1b3a2fac8d18b9d253a4a8c4fb864b1316163412890eb19e24624ce2941b26ba42fc29a973b2e0e34146e4893f21c611ac5d78b1b26565304af699b7174a652c186830f32b23c74c249663254e477432599250b1a3e748c4898b12fe27dc85f84d5131209449ae893f0a6a10747d2931b2836107c235932b2bda652ccdb830d2df2081c86191d12482305487599c51a0a33c48c88b1b29822e745d299591e3a61245f591a3253a4a8cb3192a7323632cc95890e1256e5cecb838baf21c637246ce880f0fde500499498592692475473c93431712578c71e834331be0124c0d83571cc65f4ca4c8d112e3e4fc28eecc9f298e438495b91dd04a2461c0c4815d1f22) (q (ReplayFast.packedGroup 6 0x666a8aeccf1193e531c8708cb32d1e37244c4898b1b3a45bc682825121d64adc8ae88c9300a654469795e3303e460c32485372f3e395c18692491d4e496a8aecd0519e2327ca6390e1131243ac95b8cb32d1e37244c58d9d300a6544697981f23065e7c1869206b3371f0c9e3565f8d76597a753c93f3305447e4c482e722de447c79e99270bf6445489b54cb92fe107475853eb9b3a3724c02576f993e5f2c8b497b8a3df262c0ae91eea14f505c8535157a19a4f4aa5ec98904a2262c4c0804d06863e64b8d94bd1b92455aa5ec98913160e0c1b7920722f60864a5e951ab2df262c4be804d06860b84cb790dd2ede3be2af4c9892bd2594497c807f058248b2a9bc80d2a6d588e871923ab2eb3724c84956927be49dabbcd73b2ef1574678e92752cc53e661a29816a477094481893169db355ec80bcdc9275d514e1819452a84f5bac9d4866b0b1a3e9499298af08d6509a874c6b921d138f63529736a773081c69754bba1d636746e494bab35319acc8b858d13161ae449e8471291a5e0cb3e87c31e4a4e5c36e99a92772252c71e5397a72e481ac6cd16b25e953c6b83973aac0b0c0cb0255539316554c20e897e9d6f0d64c5489810d46202475b5553aaa653c4aa9897d31b2405c7f5897f0da24c4435189212926107c8e58f792c965a1c4a589510a5e562445f931b08a63b6491d8f990b9553c6c4f89809fd74d041d293110d4624848c4897f04c6607c7d9841f24ba3874b438f4f061a42749b5852f2b12436c98d903b1db2495a80bd189313e260480b83a512fe607c7d98feb29e1405e4bf86d12622202435189212926107c8e587970eea405c7bc968712962544c13852f2b12574492b997526354316351892132ca4f5440486a3218a588c368996527d56366c6c841d12fd5ebe99597aeb1b3554c4bf8eb1a6223e9420f974126363d3c995933a9d6f3adc75898d92f0e1c32c6cd78731b25a527cad6230da265949f35553aaa6260432488c70a6e3ad47a48f95131209441d2994b2bfe1a64b4394cb10924862a65c3a5118e42c4c8e994ca433652cb715553aaa610744bf555392fe25f4aa9898924323e54a658ea70da20e94128994b0952107c4fb91873336166ca5f599b931234148758cf119664fe41d290b110923724128994b1a5e35c48c89299173a2e94ba98f1d182a2f54b1e92b121c24adc95f98f52eb22f7c2c6952117124a44bc6925f30365f4c6888d272af63674bc854bf92a6210ca5f8fc1260641b4ccd915c9d4f5e9c4bf89f7083e1b4425483a504a2652c8c487390e663a9c7b790d70b36254c42194bf1e9e4c0cccd906c9d4f42ec1ca835904a238bcc7e81371d4e0bc417c8f38b0ef60e44a9866b27525f1c499918d08ca17dc3c39112a997532c20e897ea99725fcaa994cb1092107cc3b88d52efa12a48f15877b0ee554c90c841f299621247ca8d9d1a5e4624cde8e2f0276465c09b8b9d12fa20a48c38c1527f22c1cb9d952b2ef232cc94c8fe1174a5d4c78e92a52efa5a1c6b891911cde37246788989216a35fc58d928b2e725ac4bac966125624384128994b17aa5484bc68b892cd64a04c495877aaa65df420f84a92996212439c91e2a30f461c97a51e3927a5f04b6b853f2b4d532e7378f9513120e9485855218c92231c29b96e29f2b3e5420e897e9f2b3e54aa99521221e25faa90c98904a20d6446a858d2a422124b75897f1f4a19ac9c28a272a3154864c4858d216224fccc1897e9f2b26247ca9521083a25faa90c58d1312554ca908b890c92231c29b82512996478c424938512fd5486aa995211b92443c4bf5521aa420c3c424898930ee094468293f9243234bcaa9897f131243ac94c94d31e3a61247f091a317d64a8c2c68cf112fa3e943359385173a4c6c513969525223674a8c97390d5e1d2492696eb17e61ce4c2e92a7300a0b9c803821932313e564c08649118e14dc8668eb51e9209447ca8849270a25faa65c97f221f2454be3841f1f4a411c98d910eaa432624128952110864824464938512fd5486c3b8e35131243ac682929929a63c74c248fe123462fac95192191a5e33c4aa98dc921622f545ef8bf330ba4a9c4bf893f0b1a107c7d2866b2f064c6c34f8d9d22f642bc904980511925acca90932b1eae532c91991beb0ef554c8c486b9127a61dc98d92e510925b5c88095d50e462344c40853d1ea65c5c7cf88c30f861ebcb6852e5a31224f490c92e52efa163490488c912fe107c25497ad08e23edc7a7924f28f254f4aaa85bb1cad3e562c68e351f2a478e1288e5723c561de2c684690bfa61da72bd1152bfe50d49bc8e56b2f72124cbd4feb9c3a0c347f5521992fa262412c918924320e944bf994b083e10744fb91ad303e3dfc25499572006163493394eb329a60e47a7852f0cd6657a90cd219083e25fa90cd21906b223544c48259248625fa8d6c9891302231c29b98672bfe53c434c88492d0e63da7f9c97d05be607c8578e2f24060c341878ff2a487163420e8fa50cd65774cc1931b0a6a42fc49f846b3296490a90cd219235a107c4bf51ad931246b44bf52199302192446385371d6a25fc463898904b23e9490c88492709486698d85370c92163471a99b30d3e4ea489b51ada31225f4c0f82df04b210742548fa5322e19ac8d68849061a0c3c84e938526d648647b988c3117e) (ReplayFast.packedGroup 6 0x58f48c892b121c2262420f8ef730365f4cbc9977d02d2058cab991e2ab47231cb8b8fb72b4653e2bc9cd711a0a43acbc94ef797aa2f7c92f99172f1a3bdca4b54759ae234148758d1128e9596eb2d9402af8b4624aa9897f22b6107420f89f7173a3adc8ac898925322f5494d8155182a2e94c3e963d31ea598c0ab8159131645bc4be97c52312554c4bf915b083a107c4fb8b9d1d6e4564678929917aa4a6c0aa8c15174a61f4b1e8cb323224ac4870898931ea598c0ab81591b3a262c8b7897d27f2508c64f968f2fa64ab49af909f303e0b7c12c8ff3240e499cc6f835706824af4324853730ce4eb408a81132bfe4de4b5f92210d4a1a7c7a983932b0a489caf88f611cee3a047a880cb21594af64c4825912fa327c6b8919119e242d46bf8b9d19662f540aa8c1522de2c1c5c495e3194e32ecba88cf91a264af48cf841d10866534b8b841d30ed467e6e496bf233e0e4cc1892d316364a02be2c9810c9214dc46397c526be427c12c90af226e57fc9bc86a50d3e3d4c77e8f850dde1b9476386bb2b0a027490b57c59302231c29b8649131236748b792ad04a2392c89b95ff26f21a7c3818efd1ea54ab68c88cf11966327cb4797d31ae24ac48708989216a35fc0aa916f1a5e52fc6e494ef2ea232ec65395e30c9214dc46382511cae5afaa5fc6d109522454a5f5423a846262a8acd0b51afe4a645ea929b02aa30545d2987d2c7a63d4b318cb302ae05646ce898b22de25f48c892b122b22c1c94c8bd525362e94c3e963d1966464495886a3124242d4c7a96631b3a262c8b7897d200e35c4c4f92ad13022e24af1884920b242749fc9679303e606caba88d51a5e5f1458d98470da25c9cbf3969f1951456664f968f22b22604bd78ef930815ebe8b7915913021a8c49090b51afe36744c597af30824d7cc0f9267260e57fc7ad852f1e9e117c93457af8d4624844c5931b2b1265a49af924924ce4f5436897e6b08334bcbe28fb31b9261028acc9210c9214dc8ac93792f5d4ab649096ab240e2604324853722b24cac82f4eb793160d4c8ad955323124dc2749d96926223a4cc3458419ae2627caf19840b0fb61f4a69515b92fe1074aa9915b22de25fc75b92ad0cd624f4bc18fa5263611c499297ad0e72107ca13948d10924cac978869f32ca16ec2de8862b23742bcb4a88492e2d3ade4bf841d1d6e25fc8ad8fa5255a19acaa9897d26362624128898b06b245bc8c4872d0e721c9c399841f32366164424932b295a42bccb28f5708d6082c11a82311e9a4c9485f8f911cc24ea4a0f8e6d1eee493440882a324fe0e741b2926b324e3ec48b181c29d6f25fc4c592ad1d6e3ac28adc97f2aa6456c9564f9bace209441d0898b060665347cd925aa2b748fc4649185221a1b74335916f0e4e1ccc20e823504624f644c4915b08e259c499297172751456e8b783a104a20a8cb3382ad21c63e7c8ad52ad92fe19acaa9916f083a107c4fb9917255a11c4a46893d0d724c943dd97830bf217fc3e186d1292a252c80752ad92fe107c95694cb13024334a378cf1131210748878dc91f4a468c94c8b8729a63c74aa992751fc22fac95195d1254e2e7494885370c9232cc6ce916f12fa341412890eb1f4e4334a37898904a233c47d2931b23464a64a698f1d24ea3f845f592a32ba24a9c94885370c9232cc4c5916f12fa447c95890e1118e4eeccd393b928de262417382511b9242d46bf8cb31316468c5f58d9d22de669c6b88e571c62081410c968104125c9c71699271f2232a4a078c152a453e9e64f88c7298e5a3c87092b71f4e34bc16f99511cae4574c9395169f4f26248758cf1083a443c9f55517a7fe586eb0d940ea777262417382510442395c918951b20763e2c9d4913d0d5e4932cd3d367240e2124a13546fae824c447a752ada3464a64a658b8729a63c74aa992751fc22fac95195d1254e25fc4c085370c9227dc20e8cb3131619ac6ce916f06a643f48c2923f0dba5a0464f88c9255a4644c23946f21fa1b744c58353060645bc49099a7226d51bea378fa5127a67149dd88912a2d51be94c95d119665a048c88cf12fa6262436e83030a6e19244fb841d0cd645bc8c48d05074209448758d11256e349ca37898904a212a48b7897d06de254ca408fa726aa155c0c48183031a64148a593faa8df372492d8d71222a44dc9bc92c1275244f4a37869f1e3266ccb208f3b2af63efc697990923065d6a79dcf3b275d45768d18beb2e722fcc7f48bd52e695d6e653975aa9974a644bf8b9d174a27dc20f841d1fc22fac8d192a30cd6554c8b7897d23124fe4ba98f1d2ba249d495394cb22ba532c4c4897f083a262c335955322de0c0c91f88c91f4a59c49ba97172f06094489f515da21e645c7d2915d1f4a4c6c4c4898b12fa0d0c7cc99a9297a081cc0f90dd32de637c9b38f2f213a0dcc0d498af1c9a597aa5ec98921d60944682898b068637247d28cf123464a645d293f92ea63c7493a8fe117d64a8cae892a7196636744be8d2f297a192429b90cd223e4ac487092b71ae24afcbc8957b1a4e3444be9968126ce3cbca1354bd9a5e26248758d0512fa33c48d19299174a4fe4ba98f1d24ea3f845f592a32ba24a9c65995e32b76606c87092b723225f4c6888d272af63deca5e515d8da24574238948d127a5254ce296b9264a5e0c9e4894b11a2)))) (q (q (ReplayFast.packedGroup 6 0x60dac1ec58d10121a8c49088c9307a4f649ea9391289e3d4c995875d0eb63aa48f68645133224accb6574b8d462484b4a991b27aa5d2ac30c97f1316639c4c6512d8b1a19ac97f58e7aaa20efc36891caabfb47dc75b53db97122c747e98bd517be3054cd6966a9d2f19b483359bfa19638e2998c24d05e663f4ab29730adbb2484b6e931b2661428e6e4898919e243ac8b498e8a87f50fc4c689532aa550fea1f90a312fa55448fb905512fa1124227849d2a76231ccc799bf26563a5c2cb85572e2e4f6cafe98e6a98725f4325880b26226264a619686b37f14dc4be849d118e663ccdf912d1e9d59a629e9668a14750fc851897d093a262c82a953b2a6e1124c30897d20aa112446386d1101e46e424e864b077e47dccc78f3f265649c435a8f0f0fca1d0cc3a9018b0c36184820858d2a2150fe4be849d0c96203ca1f90a319664a645ce8ba530fa3c744c093f917124a44b9c96b11fc24a9460a9759254e464495886d1131625f468290eb2956254caa88dc91b3a47dc6b890b5337e45a497792e71afe42244be880f0c961154aca86a32b121c2cc1998511c71422667898e91a5e081c3f39088a87f2624c7884552dea3e6e4be898908aa203c7cd97051dbe4c6a977c25121d646446598d05193e5a3cc2392b7338725f4368880f2b0e3724659849d0c96262c2c699c32fb65624a37897eb3876544b389749229e4454ce1516997aa410a844cf2f203e1bec3788e38a95725f4baa897eaac34a84caa50a392fa12748519561131a254c2cd94ab2a4e26344a9859b12fa422422490549f135c5c7a95561a14643344be95612aa247dc98e898b06b20804c5488c7240661cc4bf5525a0d65e4ac39c58d0a6e25f424e864b20aa0884112944d2076395c918531d92fa127482a880f331e112498e9872aac325f4baa897ea147428c4c689532aa5428e4be849d0c96163485189532ac13e6e4be898927121154ac49832a68355649c450a38b1a25f432590a3216a35c46e48b0525322e745d2987d1e3a26049fc8b8925225ce4b588fe1254a3054bac92a7291e327ca638d9d13160d644be849d1a0a4d04875825112fe52a4baa944d267e5544cdf8f9b1afe54941d2931517aa3e248218b1b194e4a04a05967722d24adc977943f1a5d428e8f6866b12fd54964c0948f267e25f424e944d0b1a4a645d2987d1e3a4fe45c492912e725ac47f092a52eb24a9c64f94c71b3a5f74653940b2cee54948758d0525322e94c3e8f1d13024fe45c492912e725ac47f092a52eb24a9ca478c9f298e5f74653940b2cee4adc5f591a313160d644be943f24f62f54b9a55259a5e5e4ca928cf126225f6c85195891e9d3e6e8a78f9aa68325f4407849d0c9626249c493412fb61154490983326565bd4800543f9b3a083487f991b287e61547a952739e9a427407092729c4f246c48f8998ac374ffcb17961ab13b2cbc59696150a0603347ec5535904620143fd514592fa123c74f9144a5c334149705721874a05640b597209e7b24ac3e892a0aef340941798f82a0b34164bbc8f3d1f125e0c85f82ab127e54d2970d2e125563442bdccd0525764adc68890eb19de41aaaaecfd51d994aae955955d2f7163a6add97c521c263a2b4dd0192d363d4a751c6491d363a8cc4e55f7a87a4292be2ccb330365f1295accb32d1e33c468297c5194e344465d8d27256a50248c89750a62b02141559316abf357e498a573385be0934b99813b026e57dcc938e269cf339e4c664f29ada23ca48ec51e5aab24792a74cca9197653a2a7cd1912da5389e7138f509cd326244c0804d1cd1493e9d4924ea0b33a6474d8f3caef33a847518f3ca3cf263448a859b12a61dfc49a91e6b21335c458392991fc23c749528fdb256233c48708d05256e4afc4be92912e725ac4bac968f2fa63444693957b2a5a49dcab499092ea232ec653977923253d9680794251ec95f168c897d2a2b3042cbd44eb7a2b626344a99553931a24ccc99515b9316456caa98eb706b246249b84eb79d6e2c1c94c955322b62f5494d8155182a25fc5ce8ba530fa58f4c7a966313ee107c20e8cb302ae05646ce898b22de25f48c49159131233c48c892b121c25f14424837f20b20dac186909d29f24d7c77c82df26d64c4c90b8981170e63dc64f8f852eba14dc4639291123e246cb4791f90aae568c68290eb256e2c6c77b9950a9f3554c8ad97c520b221248c4897f083a107c4fb8b9d1d6e4564583929917aa4a6c0aa8c15174a61f465998f52cc6367469794f912fe12a4697898b2f8a554c8ad8159213a0dac82c838306fe21248c4841d083e27dc5ce8eb722b233c494c8bd52536055460a8ba530fa58f4659898931ea598c96f897d27f212a46978cf125322f5494d8155182a2e745d2987d2c7a464495890e1131263d4b31815702b236744c59007210e0d0c7cc92f311aa0d5c58d94ef118e5c5ca5c977d27f226245ea8b0725322e745d2987d17be055460a897d2cd605a40b1978d236a41cc945965b27995df6c0d97d328ea5df48f154ef9ae246446788989216a35fc5ea8155182a271c583897d1712578cc0d97d329de5d4465d8ca925022cb4b0a816b315e4d64cc486b91cea5d3296fd0eb27d63414bbe816902c64b7c8f154f993022e1c58d841d22de548448d891f173a4a442548cf125322f5494d8ba530fa) (q (ReplayFast.packedGroup 6 0x531c87092b7257e37247c18ca720d63444693957b2a5a49dcab494092f9649ec58d8bd532465cd2cd6c98d1316639c4bf5861971253244c09861335a50fc5ea929b30fe42d46b88d7f27f2305468298572e3634bc6ce8b1b1fa663d45ef975921462e74beb571b92fe615c4c6971b074a262cc3099ad131209449669907040e39e2c2bc98d1302523ccd6571b931a25fcc3092cd335a5c8460a8b892992262c4c08343131250fc5ea929b30925d64026971b30fe43ac67890b51ae235fc6e48d0530ae34bc6ce98e92fba3f7c5ef5857895219ac2c68fa513160d0ca1f9817320e081caa78f2f26ce438cb7598571d364d74c57893f31be597ab90d48f130166b64c692cd320e61844bf99ad2e4226246788c9f131a0e941288d7f105e1b4480f94b91312655c73c54b99a5e1d3c3a494b9171253245ea929b232232cc85a8d711fc230546828fdf29755c86cd6897f0cd616347d2898d259a641c254882f0da2645c80f874f0e961d343a490192f065cec495953713323c24a6f4e7989521b44417901f0e9654dc9a687490e9a19acc8b913d29be4d44768954f0a7a5cec2f48f092202655442492a124920ab473c5537929654dacd6d86119e2305464f8b8929923f844c58989131a66b45ea929b254a3f6ca1f898116363f4cc7a9759298e43841d2897f259a094425499071b9219acb908d2f105e645caa785e90bca4c244a58d9d31225e4c880906b1092578c8585309931612a4335954f0bca17a4c8b882f06b254dcc489101109252b4984820b215d605e1a09816ae43263412882f3277e3874b9099c9061a400acd6d2cd131a61844c4943f131626046788d9d1dc634bc64f8c151fbe2e24a648fe123462fac9518fdb1b923c74c249759298e4384bc9906b2fba2f545ef4ee384a24efc16f93cea59b26344bf98612aa2262c1dc92cd1dc65ffe417943f13120b9c4c589810686094402684a90b1a5d548968e6329ee39a4a70920f24f24454b288e532cb23d4481d8f630da2495c9d4913d2ffd3b8e4c68981291e4b365c494c917aa4a6c64f8c1523463f7cc7a8bdf2eb24b347718ca7335a59aa966d0b51afe35c44c6898b077e34bcc30898921d634146788c15193e2e24a648fe117aa4a6c9528fdb1fbe63d4bac94c721c24adc95f92c51b924b346888d272af654b46c28d931b3a52228d7c359131a0e941dc8251223208dc11891c72d32594471752cda3225f4a7c1d7dd17aa2f7ac30c97f131626044c6943f30c20d0c7c192cd320e46bc988882f0952260402689210d462024368962520da407c3ba895112961bec3a786fd0e9261a489093d51ea63e34229862925f946be4c0898b0d464b34c3082071e5e3e0c1a19367131a641c4bf882f09522484aba98270da21cfcbf3937d0e9646bca9b934cb0af20bc254866b1da21b4480f52cd931625fcc73898c9f0761844c0948f1319641e8fb8eb6a9cf2124aba5861b0c21a8c490897f131a50fc40494e7320e20bc3688f83259a367440499070da225fc254882f21a22634a7383a530c21a8c49090b51ae235fc60a99571a5e3f7cc2b88492aea57f480f96bf20314b3696688492aea5d2cafe96bea59b252c4a888090da212a441790d1131a0e94351892113162604857858d240e499c924835706824f649ea97452bfe5f9c89092791ebe114c7c595b50c9618649088eb726a24b3473c51af88a6252c4a8880909521fbcac191af1dbe3b54ac656bf8cd66642c2bd1911966327c5c494c91fc23c749528fdb256237244c6925d17aa578cc7a975930ad3e0e40499070da225fc254882f21a24c44a7398610d4624844c58981131a50fc7c18e1d32ae5afc424830d2aea4dacba5983b11aa0c84a6a8f55261600fcb4381272a0d535674c898b061a1b441d288090d46248484e9307010e53547f594731cf160ee9888809105e12a436888030eea3e0ccab86a312425a54c1d95ff2ffa14bc75495c4ad7f4c44404882f09521b4440187751f06655c868898d074a1a8c490898b2d7e4974903926724925ed49ea95ff2ffa5f9c2978f552d823a9422993070d7648e48e982752e095d2eba588d52fcd641e4c694e7074a2024c3086a31242262c1ac99070dba1b5436b969530d2592c226877524d20944be6590793160d644c694e7074a2024c3086a3124225fc2c6990712a2252c8628849304e50944c5986129ce26341d290c5061e46fc11a82312d115096ba599670bfa11944539425331646bc32291a8a18b0d644c690af223242c486259078b1a26341d2880909521a8ca1f898b2a6e641c8c6977924ca51647c195351062658cac496911eaa3aa47ca93e70e2a427445f98c1010e266479e829ea8b3262c1ac86a312425164106924b279e5d2c84e82df28e6021cccf54e7b0c21a8c490897f131626044c68fa50cd65d04a73897f2e826184351892113160d64aee86dd0daa1b5cb4a97fcabbb262c1ac897f2e8219ac2c68fa5101212a4c3086a312422604a1f974b041a57744a8894b307a3bb44249575105e406438a99691092638499d5969b2d23aa49c998ecabbb083440484a920d9539e41786d1322e539c4a5983d2bba3c9c42495752032407c8fb8eb6a9cf645c368882f0cd616347d295372eaa3adc80f92c329cd5776c8b86d1105e19ac2c686a3124257749f195751d624b0ac76d1ed31da) (ReplayFast.packedGroup 6 0x1f943f58ee31cfe407a8f6d0b51ae2468c5f58d051a5e55eca968d851b2645947458fe32e5e3ef46c88d811aea55a4a0497bd24f62f54b9a4fb3b0c23ecc4bf4ea3905e4d1acc1c8d506b2660ab4cc959131661847199552b0c36184324898b131a5a641818ea3131209448f6963732e225fc25495370a6e5d2488a91372fe25fccb9e83530cd64d544179371330242bc4a891890dba634c80f5637b0c226344bf99ad1315524e131877729253a8ec4f9860a3db2634b4c91ed230a2634c308ea304a2627c4c44ea392fe19ac2c6898b2d3247b4ba4911530c219244c683031d462624a1a853726f2406446383530da25fd42548eb7215e66848d4c3a103d208d4b3390e32a9d3a8eb4c91ed13165d2488a858d30c2192475191a9118e2024b1b51ed931a262cc3099ad12fd5a662c6898d2d32641c8f698c3109261844bf84a90cd651849aa891f12a220bcaa7999131c217a4ccb5461b0c2192429b91ed131a4de489b98c3109225fc25496990cd6175c9aa990723b225444a58fa3118e21aac61d1ed131a630c4c498610c9225fc25482512d3214dc7259137320e19ac2eb954eb187627cc3051ed931a61844bf99a130c216344bf866b09524d544a589510c9247b42ac898d2d32262cc8390cd1f4a630c1ac88c728c220bcc7095eb0d3238e2b4cd861131a262ccd6897ea36744848d958c3b0c2627c4c4853712fe630cb4c94d1269245bc2cc968721764caca67534992fe4d24c30898d318660544248537118e3e8441786d12a6e12a4324866b322e57f480f874f227a54847c5891b1d12419cb348f52b02b6184c4f898926925a644c6897f04a214dcc6186491c9644dc41786d1227a57f480f534992fe5a64c61898d30c2627c4c48251131614dc463864909520e941ac9349302a0c3442495370cd643348f692412bfa15644a8930721764864ca594cf1d3257b47a78fa328d14c1e983805726e160564c68251074a42c472594ad02ae0564c0a95feb18726344c59861335a25fa9a4c8c70a6e19248b785970b32471c88391152bfe1a64b4393492a1266d420599bd0af566b62c699acad3361844c6897f2d32668646385371316163433599a11f4a20bcc8b86d12a6e641c80f92c30e9e1d3480c93752cd2246ccaa5699ad322e1ca69898b287e26344bf866b30c21634cd098c313121924254924123da155c2ac9699170e641cce48d2f1b3a33c460a8c9f23462faca648fe125463f6c6e48f1d30925d64a6390e12f2641acbee8bd517bd6726128921f0fce67247ad95eab1876184c61897eac73262c2c6866b33424334c8395eab1875344335858d0c9247b440497410da2155c7a78697318658e49eb5699931a5a64c839861219a231c4bf866b1f4a163432484a923da663c2b3856d2e761b4441790190e261a64af55619994e5862b4cc58d30c226344c5897f335b19accd05861931a262c4c09861335a0d0c1a99699060650fc4bf97552c0a53dc1dc917aa9ef262c4c083432d3212a4896898904a239a488a804d29c2398c81882e729ee49e4907866b0b1a0e84b288e5325f259647b181e1292240eca3294512f9d58161a9960506865a6418198fb0dba472ab4cc959247d66b64c5898d30c20c0c5c494c91fc230546828c9f335a5a646b895df1a5e65d44bf95df095266b44c5898d30c20c0c3689699229e202491f8e55335a262c4c6986106065a641d090c49cab20bc83690d11caa20bcb388e9321923a3c43d88732d8165d64c48cf121d65cf4af1815702b22f54653929b254a3f6cb2a8cb32c32464495890e1256e4afc6ce99752af64b84b4797591fbe63d2aefc98d30c2262ccd6969904c63874bf895dead3325fc4c69861131666b4b4c882f27b625fc4c69861335a453cc8886a310124e3cc7353db93120944ba49115229e64447d29671320e66ec8925699ad3226244c59861335a263418183a104a225fc33584a903d2641caa790e3053208d49cf5699b0c266b44bf898d229e1b44404939131cf3e94b3896dcb35b262c4c698611b9255441df8d2f335a54dcc7396990da24f6c254882f211e54d4836990b22ee2c6c4c58353130259c4720874f0e9a46bc95a99bd0e461c7443b88a7263647c47b24e41931243ac60a8c9f171232cc8c894d313160d4c4c093f9203e66f47208b9d1b3a6422c85d3db2d322634aa8898b077e12a483686d12a6a20bccd698612a6e40e480f91aface24d3495a5039a31240e295ac6ed0de638e29edcc15171253244c698e71312262c5ea929b163a3f4cc7a975921d634146788c9f1fc24a947ed96991966464495890e1256e0efc69795511b92468c9ed8d9d25695a6660a8c9f171253247f0898d31ce2624128898b335a61845ea929b254a3f6c8758cf11ae20efc69783b307725544181835313024fe4a1f8d0503d225fcb4c967109522c6c7e998f517be5d64a6390e1256e4afc36891af211e41b4c858b0710225c5cc4e8fd522d2329c8358d111a4e55eca96964916362e24bb18980ac9337244c68d9d2c9251f419e956921e266bca0458158d4a6052990c98d0606388470c815724f2391499058e7931a262cc73897eb35b26344c599ad1312639c4bf4f83afba2f545ef59adb35a262c4c093f91b3a35c44c683bf1a5e43ac6828cf1182a327c5c494c91fc22fac8d192a31fb63f7c78e98492eb2))) (q (ReplayFast.packedGroup 6 0x944aac8e35230e3fe2a0ec97f1302262ca0e882f06862634b1498e104a255644c497c3231563864bf8981283a524e335858d29fe262c8bc86d1105e2634c8383431e4e1cec357873f2c52524ca7f952702b60574a115493a4ba24fc9ae8ed0a83b26344bf94ff2a4e5074a72825129262622a0ed53729fe2634c83897f0da258a47d2858d0cd650744a898e1283a670c4bf866b1316549ca7f898d320e2604368962922d665948988eed295a082c1a0833d2c2e3e440dc81b11c6a656cb7892c3073261bc40887d710120bc48eb8f971312438c7ba92592bb14b0e4c0898b29fe549c776834122d62634ce194ad2262082cb0b81b9067a3e449e08d2f32ca36745c48b1b12fe19ac2c68fa50da25bc4abe893f07324d74aaf92d325864d74a648fe123462fac9518c9f1fa63c74c2492a91b922f545ef8bf330ba531c8458b072aba3fa4653940b2cee5e4cbe98cf11cfe4f62961c98920324f62c70c82f31c24b0c80f9019256a14d49ae90d12bc1656e128955932b62622a0ec97f0cd616347d2953729fe2634c8386d12c525074ce18b8929923f848d18beb2546327c58d8fd31e3a61249548dc9131a2604a7f898b2a4e41644078809160e2624678981704a24474a718bd51a5e2f7c5f9985d298e4384847952729fe26340ad815d3301423eb9e90b1073a36747769793067a41ac969908ea83b20bcc8b941d2586407cc7090190a6a4d74af0d13f2bd9423eaae8fe8a0b3549ca7f996512fe3e944c686d120b238d4847898b2a4e25fcce1962929c641b2847c9890d464f649ea9018a0b3056c0ae9980b3872e24a648fe123462fac9518c9f16363f4c78e9849255225fc335858d1f4a262ca9394ff131a641c6e486d12c5234144be8b05289a192ca54880f1fce3e6c98d8bf321d60944c2e8bd5298e55747f48ca7281659dc95b99c332ca416484786331b3a4f04af093531a5e55f49c2932b2f265d04cbc508f92fe25f4a9386d12782423ace1c98d12fa192ca268f9b04a253fc6ce99c2a83b5074aab55e1993e3674682815b02ba578ccc08ca71966502cb3b95e1256e2484c2799509f3726247cd98f0abc3561ca21908b33025782a1fd449289557e67aa841f316e3d32a7fc98b2a4e0f04a7f898ca2431634417866b268e5e0c3a4901ea51b12744bf882f2519563e24e859b0f121e1c7ce9368aa3f1564a8f4ec5973a3b82af0d0532d353fe64be8ff9093a18bcaf053dda74e4f72c30c6dd215d549ea9398611d8a254c2cd897f09524c0cac78843122a4484a9b95f9131650fcc30859b23da4484762897f0952254c981898129e62624421891523ca563c7e0882f21ce41b43688eb7265e4db4b77835331960eac88698172aca08d4b9856efb266224c4478746abf357e4417906d0da25bbc9b6901eab1f6184a7f898a9d8b61844a9897f287e3b144c4898b2242563ca5795f92e664484ac791ed32ae43bab99c303326620bc449888f20ad57e64c5912123da618475b95f92071563ec30859b12fe262c8908e33326621dc7628843122a47b4a1f95ed24f2563c1db8989130203dc1d583532e665174906833d261d563e25493032b1d3b16c3089531d895bbe43d88732dde415a762cec530c15296b7c8eb69f3f1abc3a48f9ea24325fc254986112a64484c3094a512fd38661878e18a24325fcc30859b12a612a498195371f8220bc368912130c250fc4bf89530952262c4c0859b260653cc4c486d1105e3f0448a884323ca47b4aa393bf299a52fc836841f265e554c1ac98cb1c66605c477956522025cc491d823d31024d42890d3472242563e368882f1f8254dc421891512a6166cac79933204e419c80f841f208e14bcaf688a510e221d4c3c5121b0c224544c58e33320e407c3a587490e9a419c890934d27d23ba48e98f6aaacb0d640769565026e485402b990d010e058484e92731c426602c86d315262e6434c6e95670466599a9dfc98b06b2618448a859b1086254ca1f897f095253cc4c491e523da551ca9b9733277e563cc9987e5125a4cc47179177036606f48c492ff26a2624498b95ed054a0aa4856920aa77f50fc16f93bf30c2262c71993ceb1d7204416f906ca9e712a44a994f2aa4f61844a9859b2a4e455a8f6d1ed30c2166c4a9952722ad5f5664f8cb323225f52a57c24d295e0bcc10698eb28bd47b6c3089532aa647b482e9185131653fcc30505db0c2166c4bf866b28363e944c594ff216a210c48a8d7120ba26248758cf1182a468c5f58b8929923f849518c9f1fb626049fc91ed06a6341425489532f8e6224baa8fdf0606641c8a78b071e3a42bcb8b9849173a3674afd97592522531cb9c90e12fba4adc653906b1a22349c96094090fca3b3aa04cd2f2af654b49638b1b250e5f2ca0495691aea361c6c991651d163f8cb978fbd1b224b7496d92d7235260c2a7fc9591c66554a82ed80d30c147b6c30897f23da192482e51eda3da53fc4c4825112fe5a647d9972130c2650c4c58981287e0d0c4a9912d2ffe39a41ab836d22f547b6c3089532aa553fec0698609f673ecc4c490eb19e230548d18beb171253247f092a3193e3f6c4c5898127f261842cd897f0cd6506cb4c89331afe50fc68289532eaa3f7c78e98492eb2531c87092b71ae242d4a7f95531d6e2e746ce92912e725f74653906b1a22349c96092c523da) (q (ReplayFast.packedGroup 6 0x34bca7f8d711316549c68290eb04a244745ea94e50b1a4a7c5f591a32546524c583929925365b149d68b8729a62f7c5f9985d254e58e4a929115124238d49308cf102b605741ce9007261a36748bd920731d20d3c19f8fe925a62c6c7f25525a3462f5494c929b2d8a4a7c9518b8729a62f7c5f9985d254e42d4a7f94a51afe4144697941d0a6e19244c591370bf217fc6ce917b11aa0d64a928fe92c5e3a7435798651fee1d5478f955b305e43ec49d895123e158be9d4962f1d8954966b88d0531d2627c6785639a75a549ca7f898d04a253945f5858d1b924144697941d2c72549471a815b02ba6602a92d89f19e2468c5ea929925365b1494f92a3170e534c5ef8bf330ba4a9c64f94c721c2231c29b8649226e57fc34f93a9173a58bc94897351b3a3fa4a92530da61a4c7a7fbc73d14661d029d6d49329fe26342c691b9283a14dc3249527131606849d6804d2d5608141048f912aaa25fc7fb90811fe14eb6a9394ff131a0944a72941d275a38d40c4987d2a4e262ca0e8359310d61f6cd0897ea75b5074c4f8cf129fe549c5ea929f131a0944a7291a317d64a8ca49929925365b1464f92a9131641448dc81a10b1a44748758dc91a5e14dc68293ad173a2e94c3e8bdf17e661746ce980506b245acc438eed037206c419e811528da4872a49d41d29fe43342c694a50a6e19244c5900d29265fd4923884522f623541ac985f089244248d08f8b1236247c42b85f9318a5a6c20699a51d86654a923d52729fe5074828898d04a21634a7290cd29265fd4324900d093a14dc4c592471236247c71a913f02b60574803917b24ce2354b6b840d1d76669431985830b0e43eca6e5247a9fe507486697f5093a52948dc85370c92262c89b91eb098211248bd88d506b25a9cb75951f27523d3c35a924730b249bc3a096ad104220b44528ec32da22314cd259538b0e654ac2fc49d26565a9ca8f57f58a6e19243688f492fe9524e24e941d2a4e53fc4c6825129ca43342c694a50da2547cbfa949312fd5fd6806849d118e104c40797f52b9a50c47a784492342617cb4251b9a372210c4a9891512fa5074ac7950ca37325f48dc898908aa530ca0e51b9a3722634a7f918529fe549ca0e864912fa2634128858d313233c4a72900d23464a647f08bd525364a94c248beb21d646e48288dc91a5e14dc6b8898b1a0a35fc85a90cd22f22e1ca698bdf17e661749538f0b1c6a44fc0ad815d200e499c6ce917b26fe63a446a915d108a526c2249054a2bb534cb6b8b9d2c5e4a448ae4f0ba2f25074a7f898d219a16344be9051296e14dc324913723d61124785897d29fe26342c6941d0c9214dc8f58449226e17e486691b920a252dc24e898b0dba08044e9951f1e4e3d3c99586b51f724d8c8bd4f0ba4ce57fca4d86951e163c349d4840d26fe6694b1a8ec30e8145e6a0e952729fe2634866858d237225f482894b7093a14dc324898b22f20d0c3688f272a3e45ecb55820504123e44aaa8e351fee44dc22485f91e9e4cac35a8fb926c74d8cc2c874126f620b49b251b9a9fe25f4828898d296e1274a0e931d118e104c8dc86d1101e165c2ab9431273248047a95051a0a22624c54941ca0a3262ca7f9051040e4e7c4c594ff2a4e4a3404f9051040e25fc254963f204a50749828fed1086499cc899921122a14dc32494a5323a4d84ab18623239d62fe4a98649317e15648ab528d92fa262c8288207260a53fc9cf963525194146a0e930520a2192429b8f4922ad57ae4bf882f2bd541468289527310606844c5936906a6027ca0e930529fe0b7ca40982b283a4c144c594ff26d20d4cc3089150b36231c407971cb057487408a9208a0a3507446393050a6e26244219050a6d3507498285370c924da4a939883283a627c4c4930529020b7c463884332422454b6f94ff294a027cb1481a13056507446389150b3614dc32491390e9e1b44bfa582ba43a0454c15950922ad4da67a49156b1075074b14930512fa231c2cd895320aa451c224869931064da2982d41d2a4e4c14a7f898d04c653944c5989f1312538cb1cd41d334225fa982d4ff13164c14103939f260a53fc8bd88d5283a263486694a512fa12742c6853712fe6314417866b2a3e58e4b7388451f714c16a9394ff13164c14ae990eea60b5074a7f94a5219a4c72b8ed00d2e39660e499998520a66532a0ed52713162604b1494ff0da225fca0e998322f220bc982918729fe549c0a981513051461e8c3956ca60b25fca7f89811316660c8bc882f06863c9ca0e89530b361b44b1495530cd6641ca0d901f0e761abc7685983a83a254c4bf89813306554aab6d347228a55b498295a8b307660ca7f86d12a4e641c0aa98d9105e407c9a391870e9245149f458d9b306549cb1494ff31b26594a26956cb307166ca7f898b0da23e94499998324123a8c4c594ff0b3624cccc195272c52482419e90af0da26034a7f89532aa6641c499912112a6554ca93815d02b653fccc0580d92a660344c4960f2aa6641c7d29305122a5f1c335884322d66594ad5994d289a0684c0b94e3033606e40d88f75271e1f548eb94df1da2438c75c93170e260d9c71e538f931206e40d88f750ff64e3c81286a52e6e0d9c1c994652f924f74a36822931625c92751c8c91d466532a0ec97f29fe26043689527131a20bca0e94e502aa) (ReplayFast.packedGroup 6 0x4e8aa93c52f24ad66b6a52897f10563f2ccd694b7a96e456a7d5cfab10d53f2e4bf84a91f953d067a095be9dcf3b0c8fe58ef97d6468cc7754a5a94a3b9c4c58303131a245442498889dcf3b9ca9389890b3652944c5903724363b9c2cd95271312245c3b9994312fa192ca238455101663c435096f51f763b7c7a985350b81549ea938ee7317e25faa93d5271dce254caa95527a94a262c773838106da2604a9395cb03425fa471983431cd138ce773859b2a4e52944c5830d061e418c1c18e3325ea25fc335941b122a5f1c3c48fa5126606840cd990707020db4b1488492a6e5fdcb2193c31ee601ecb0098b72416438cb9293d3220e20c441184052da23b0445f9500afef20bc368901f0e923b42ae5c97f2b963b9c48a897f2c525fdc773859b0cd6506c7d2897d294a262c48a8e33109246e4a26880f329a4c6cb4a95ed0dba14bc9e984092db5572ea93898b2c5225f432583a502aa52944f39907061e212440795cb289a4cfcca58f9b26365accaf685351ea63d8cbe8898112fa262ca93835922d64c5490192f9237e53d486d841520c15f4641786d12fa2407a773c98b131a529477390cd0c921634a9389e7320e0c34187884926fa25fc254866b328a418cc8b9527294a262c186830f20c614dc32489e7320e2124c5488c72f0e4c7c4c492d104d20574789807b1f4a438c8ec9361222a5da4ca55917905e645cb5b9991239e407c7968ec1226620bc254866b239e5adc80f8ec126963cb4aa7846b322e14dc324858d09e6547ca3795eb13124894bf58e26a26744cc29b8649124262e4931513393120944899891f1f023fc477f594592fe19ac254898b131a529477385370c921634a9389e7320e21244be9945131220bcbf5898d1dce25fcc3999a09fe3060c7c88f8b00823fc2899c5370c92163489993a9226d5da61488eae9c4f2344713853710d644cc46297692f055fae4c6825102aa0e94ca59435226e175c2e985d909da44044549110b0e73b9c4bf937d294a262c4c689e7118e2124ca2820106b261cc901594592fa127429b8649124262e44058455328a5faa9bed4a51316263477385370c92279c4249527118e627c4c4897f26fa26342c68ee7294a262ca9389e7320e433498e897f0cd64e14a52898b313e26241289527061a0c3c83185370c92279ccc784a92a4e52944c5830d061e418c4f3990710925e9cb218e1702ba4012cc7d9a102aa4bd29c2d89f1312212446397170a6e192418693850952663c33588c70a6e1044cd28ebf29be20c44119537118e14dc3248ebb082218cccd28ebf0b063c6ca3499631236543a9c2d385031205547c88fa500ae3d4ca78909aa6fb6684368882f02aa4d1c9c2c98d04a216349c28e5721753bfe80c97d12e76652c49f8efe9dcf549c4c589812c5252944c689e7320e0c34187897f0cd63b9c1a1937d20c60684ba78e6b027e5ceca15948f130150ae417942b03360494091968325e61b748038ffb203e4f0c7688f632a5d4df6773897f131658a4a52898d13ce641c9be891b123e50fc4c68ee7291e2602a1fd917105e25f440786d1203e1bf43a6943ea6fb262ca52898d12fe3b9c42489e7320e2604b14937ca85726041a1818302ba3e44803942b0086480c0939116afef5294424898b13ce641c4c0962926fb4cfca26931b26ea5e1c9be86eb2fed3b9e4bf866b131652944c689e7320e6644a52898b131a3b9c4bf89810cd65abc70b89e7320e1b44417901f196624844c48251171253246e4884920325cec77f8fdf127e3c74af2994b1b3a654270bd4a5131624844c4825114264454a93830d061e418ca9b962913ce641c42497a72c863e9470b815d1ee6585cca598b721c65c9414888311e523e8ca8d88bf29393b9e4bf866b131652944c689e7320e2124773952713025abc0d094a513162634186830f20c625fc33596290b1a279cc8388492f4e590c7d2826902ba4f0c9058eb90c361874b8c95ef105e440c9ad4eb984d23d5c335858d200a14bc883882f0e9e62dc8e789891d721a8cb504ee7905e1b449a3901f33225f4698d97d120314d6ec5b8988a00b54dcaf69005114a488c871935b10623ca2905d31b26ea57b4b598a2724163b9ca8c56afa94a262c4c696af1236284c4bf897d2c52192c40795370cd616344f39907105e645c36895ad239e419ca2488bf21521c4425d9254ad5f52944c5898d12fe4cfcb14944d263625f4325858d13ce641c42493752bda14d48dc96950dba5abc5c494c91fc22c14a698f1d254a327c4bf897d295226344c08b1b1fce5ac495491a30c965294424898b267e58a4a26931b2bda5acc5ea949730ba531c4f393750a6a46e4b4a8f530a5e3e6c1878dc9041a46fc6978f5728ea5f6ca09547599e24384a3a906b2ec63fa2b57c82f2d5e407aca8c98921d634146788b8929923f8478e92a5193e4aa48c892b121c24adcaf19663303665428dcc80f13ce212419593590da2561c7a954a5931652941a991b912a65074a7f96711cba53fcc8391b932865074cc791569cbb64cc43b991311924822a52d1b929fe5294a0e91573286663a8dcd1b9313e50728dcc989283a1634a9394ff131a641c8dc96710742613c29b864904a25cf489b8e5d02ba4e7cb2a86dd2bda44f4439887b0e8146e6a0e91b9313e26228dcd0b51afe37244c691b920a2))))) (q (q (q (ReplayFast.packedGroup 6 0x40ec852517182ba056c80383c11f2242740e991bb24b6492435d91710de25902a28c98904a2261c0ae898b02b6401c1e08373073a0d948bd9207069e0cfc11097372a36067c14691bb2ee958ae04d82112af157d641595f4a77b11c449e93bcafc35f848355987927a661a81fd155207e58aa8e4c35f23915d467a494c123462fac7f08c171fb642d44c490eb19e22f5494d955f30924ac4bac90e12d1e4adcbe993c525824b149658fe3252a45946c996a93042343467c97511976329cbee8bdf1636671abb4d769238d3e169938f85105e516c7a7846b217e51449db514b931209448bb959d229602dc05c97faa62f262412890eb19e2438c2388d05262e4adc15592bf2c364b1496792cb2e463f8c835968aabf320bca2d95f91e9d44a699393a926363e2c81d9128a94f24f468251e78bfa111c8aa51f78bfa4c9c9e8959c9c7f2c6c7ee57bb876a0e5488d529fa07653228e4c1b9239153264c48f7528da489a9ebd82f27ae4f1aa60cb1b29813d767ae94d2a4ab3d9c8104f8799e2305c4c3815517aa3e1cc2497592faa14dc8d1916f2b6a068492a8b870bfa5324948898717aa05545f5929f182e327c7ed919119664ac487092b913925eecb0d92cf2e465cd4b0c927b19f260c4bdf92d9202d4ef629e8fc922de5c02a99c98b0782056c0ae998d061a54caad7d5af28b65e5297bd5b728b6567429f9486aebf261c1e2975e9c8b262412e81d31c8a546ab41c6690ce626628b6d16d2b79508e4c3815d02b6262c1e09423200e5a0c026830d25ee04acc794fab9b3a4f7c9658fe3252a35c47d5564d930e0554b26593f892264faaded2972b79587688a961ca8af515c9de91fca7ef20cc253841f2b8d4b1eb5490b5258d54064c3815b22913b9ebe293c4aa87606c65397b919764afcba892c525c2550acc3c6b91052661ab89c5fb2e253af675e8ee6a2271cec8899626ab5f231cad797190816423280bd2c13042405a761cec32a014b1e96292c6b19f1a94c674f5da8fe4b3aca0d9411eba4fdaaded2951fc53f767e9947f1fb93b6695b93c5257e3b62963d2cb1b264b1c7f14fab9f564592aa1d2cb2af6550c7f15541aa824a52963d1652529550eaa19294ad174f14b4592949f57364c6ba8faab11732cc8c892b0a7ef346468d93f705860aecc4550df9a46437a9efd3df258d5d4e9ef8d86aa5b54b49634fabaa5a361a951cd131a514aee68892ba9fc33f84951529fa53e4a8a952cfe125494b2e6e492caa52f372494b52959b924a5282fd05f130944a68948faa9df30c3c77c4faf9c5e3eba8f7c9c923dd481646a9204aa5f54bc4c04e2b9fa638aa925d24b13154476128911ca2bf125c8af4f719ee22622cdace8d33695b0674796c0aa3f1264a8f58178766605aa38c21128e1525e7f39496b073167cc1c548ba9165f127f3d4d31fcd3d267a4898a9fbb3f74ba9544fa72a513aa8ad0e12571586664f96189e933d24a8a94a5077e26342cd83cb122a56f471f5515a94a54548fb91e6aa2b52944bf84a93329564e4199056b35b20cc3a15573a03e55cc3a2515b9236247c80751f7a3ee456a7a4c98b0da252947a4897f335a564ca8a898d294e62143be8781095254e48bb91cd1eee0d6481c94a512fe12a47a4963b10223ddc1ac98ab131262143c095590efa54544c695932ce20c0ca9a81df1ca222b4af98e7b1cfa4c8403d942d24563d3488a8f55300154d6a5299ad2b2625fca8a898d294e3d24c42877d0f0212a4a9c9177239a5564c5589891eee59c4b1d88112a6a06f41ac98fd2a6e3d44cd68f77294a25fc7a484a92a7245dcc42835927664624b4b4f519ea201fccde9189296e3aac71783b32d0e3d3caf493030a5e635415c86a52a524454c1396ed298966f64bf84a92d2d40e681c99bd222625fc254882b0b1a24f4c5084710cd65cec8fd8fff288940e64bf882b1f9554e6a528f7712fe20aca9c94a512fe20acac990391f9554e67e587392a725f027bbc98b12fe12a47a486d12a6a5294c4287810efa54544c6882b2b2666b4a9b86b92dda529c7bb88d506a642ccb43932b2606403ccb197109eef52947a4897f335a62143be87810952564ca8a898d294e1b44a9a8f7722ee4734a4295931eee26fc7a494a512fe621490a917712fe5bb435c86d1095220aca9b918928c6668cc6491b33122553ccc8888f0f563c24ab05215a42a52947a4897f335a62143be87810952564ca8a898d294e3ddc8bb96712dda1ae43689535105654dc09f9991083e5a1c7a793030a5e403ccb1891b2bd95216a42911329196646368897f10564d1cb7686b9095254dcc6491b3312266444488fd720793ddea528f4912fe66b4c42877d0f0212a4ac99515131a529c36895351eee52944bf84a90da254d4836882b2a6e40e48d7901e9eef5214a46854123123ddaa53c3c1294d52164bf96ed0d721b44254882b2a6e523420f968726564c0ca428929201d52364bf882b1f95564e7a494a52b2625fc41598851f9652dc4c594a50b1a25fc254866b08e220ac1e091fb2919486e5ea96069e9352947a4897f10563f2a81bc80f2115626e37d86f122f6212471c4f4992a626344ac94b6a24b20a436891249f5f4854816854122ee521acd6d9ad294a1b447d789810c9214dc7a4932b31354f5e40293d6b35b26044c58953335a26329d1c9810822) (ReplayFast.packedGroup 6 0xf040d283952eea496cba48e7126ad649ec939451118e14dc7a48c1713165934a60898717aa4a6cc249759131245bc8c88beb23463f8464f8fdb19664ac467890e104a243ac1e0897f073a0d5c92d91151cae57fcada86590d3e477c58393a92b6e495cb0a93751ea659c49de8d0527d5649ec938d7128a2231c29b90b519e23d2460b898b2c9a53045ea929b30925d64bea897f268e46445f591a31fc2327c7ed8cb3256243844c4825121d6261c1e08d9d1ed20d3c9048e831f0e11949938673205a46048c48541203e51ecb04874b227e40827c3cf87268e4ef4c97903c9f0f34147438ed8b24f649c0cf97751ce23e1c7a4898713160f0458d815b131205749c095b728a24644a60964d17d6468c7f08c17193e3f6c65992b119e243848758bd525366124bac97d525724bb469786dd1ae24afc29b90b522de36744bf85fd264e63ac5ce8325338e5c8cb0c8cf92f7e55eca9692cb212a4a548b28d932d5235fcc27913524ae2c1cb0a58eb8bfa119485a8d9d247e3c9c6bf8ed91a0a1ae449e90b33192388cbcd84df2b4d3e1e7c3898921d64454c27935724b53e1eaff93750d3e59c47a98d7f2991649e4c38989223a51b46b888c70a6e1b749a3916f04a243ac7ba961d2bfe4454c279737324e48b46bf8e7120762e747c39774a8ab515451e98eaa3cf516cad353d7a7ae6042743cd7f309e3a1a810d02126f158566b88537216a3d2460b898b2c9a53044c38bd525366124bac897f105e45bca2891911966327c1e08d9d2c2a4c9c8f38ed71c7e537cb919189083e6204995947b2bda24f4c729542a6af35fca8d8ed905263412b0ec6a50d3e4ea4b0e54c99db24ef4682561dae6e5874a6454519e92262c4c383c112fe51448a49177037206c49ab997f06b208049bf948f213a5a5490198db1092025c1348537067e4264a33922712426294b0596ff2e1640ec9b08eb524465c948718a0b28ad4d5ec4f9356a44f26241738f7500f6489c91686a530e14d5e4bf8f49130e262c1e09451229245dcb2693570b264c9ca0d9029036206e44c4825105ce245492a898b209e24cc1e09185282e262c4e9820504120f0446a8f27323e42748318f571ee66134afc541790861b74499882f282e5b5c20e901f27563b4487195b728b649b4a025255b1b64954186830f06da418c84c81a528ee3dd48a15255922a210c4c589890a6e0b9c1289267240e644cc7f833f114a229c3528f752e6e489c1c9903b132e4954aa55357b13e4d5aaafd68f2abe611caa197dd17aa2f7a9abc8c71e92261c4c583c126ae636ca2892cf061a0c3c8319099034a26241288537229206c40dc8e5b222a0e4ca3b95ff20761a94a644e5b9e92261c4c583c126ae51448a492cf061a0c3c8319099034a262c186830f20c626241e08251036206e472d898b0256480c19d82212e6d396e72d909d00f65da47b958db93160cecc6d52cfa6ae2624a288f49130e262c1e08251216a35c429b90eb19e232cc8a48b1b036206e4b2691a317d6530460b955522f658c49338e35223a0e541a78125173a2e1caff8bd52abe4b4c5d792cf2fae1a9494d97352a2663d45ef94c924f64ac4bac97dd207632a4c3590e1291651dcb7e8cf92572426458397bf013e5b4c9608d2f25b255ecab58faaa6af2624a288f49130e262c1e08251216a35c417390eb19e232cc8a48b1b230a35fcb268d9d298225fc60b86dd0412081c1028d2f26ae2124187909d20c65d847ab807b17aa3dcc5c3929b21c63f4cc24951317be5d64aaf92b12fba4384a458ed91a0a1ae449e93f7052a5c04913853f1cbd4d5e4c582071a5e274c36e898928a23d244c383c104a242d46b8853705ce43ac678897f105e32cc8a481b1037245dc8c28d7f2c9a3674a608c172aaa49748bd8e35223a3c9c1ca834f024a2e745ea91f52abe3dd45d792cf2536544cc7a8bdf25625d64bee90e129163b6468286b921d24ef49fb97c1052e1d1429f82491f6e48a4b3e93571e4a5c247a993a92b6e3b6ca339122a8a3262c7a4898702b60574803945132fe47baa28c97f1e92261c4c5882f078205740ad900722de5934c4f86d113124d1c12882e728a2231c29b916f108624cc1c189153026644ca51947b24921bc48ff5451a8a245dc0dc81b1030e4c9c9db91711092496c8bd92072492447488a8395069e088494f903ea2e3627c4c4825102ba056c80388c70a6e45c4a1e8fd8a8a33d244c3898b078205740ad989f28a22624173825112fe20bc3689347200e231c29b916f2c9a46ec424830d213a386c8318e5b287a15048c481291fb251ec80f950b3135386e70d8f49130e262c1e0815d02b6627ca28898905ce09444bf882f0da24d1c80388c70a6e45bc8c2964d013e477cada8e572d46212484e93592dc64c4c894891f12364624334867326dd386e6978f49130e262c1e0815d02b6627ca28898904a243ac4bf882f0da24d1c6789007118e14dc8b791851afe59346ce94c126b24ea470d8c1717aa4a6cc24975917d6468c7f092a7311643849a38cb3216a35c48b78f611c523d4c99386690ce62e74967972329163b6468286b92ae61d2c378915b10c9386e8b88e1b013650f4bba95b51cae42947c551bb930e262c1e0925b240e492488a8e57044257fcada86f12eea46ecb2053b7a2de24fc1b99249330946ee35d91baa14b)) (q (ReplayFast.packedGroup 6 0x43ac67894c12c9a2fac8d18fe1182e514464f8fdb1b3a25fc4178e35061e4274bb090631eae2e1c5ea946724da3f4c94d93f721c663d45ef94572eb25f74a8d94c720d6163c8708ed9211a341271ac97f13163d244c383c1324e20bccc6898904a2231c29b90b52afa35fc6b8914922ee538c69790eb19e25304b268beb23463f8460b9451193e3f6c6ce90b11c6a2f5449f95ff25361a6434f98492eb2531c87093f72e1a4c9ca8d935d083a57ec81b8b071c7e2f7cbee906b1db2341423895c72e0214fca2d55afa35642bc186976120c62e1c5ea909928ce3f4c94d98f517be5d64bee94c720d6438476c8d05105611c449e8e2328ae5c04a8d853f0b2256bace3ccf92f7d4fde5f591a31fc23f6c94d98492eb2531c8708b1b27ee2e7468299c72fc23b62cc6c6d112fe3d244c5964d324e26248b78987078251441ac815d02b646fcc8d998d06e647bc04d947100ae0dacabc914b2c4633c4a608beb23463f8460b8c9f1fb62f5494d98492eb2531c8709327216a3d546b883832caa35fc4639533170e538c69790eb1b3a405434c8f8529a614fcb918b9d20d64c5c76c94a70bd5588e99397831ea624f47b09623217d649ec4f8f49131659344c383c112fe649c368882f268e4f448a49177286624cc2c9929d2b9e5e0aa19cf49130e262c1e093d1229245dca28898904a2649c368897f105e4d1c87e8d7f118e32cc64f964d1b3a35c429b9432ab9f2354c8d53d19e92261c4c599270da225fc41793470782231cb26916f27a224cc82783832492573cbf3947b30725b0443c888932254f46c938f49130e262c1e093d1216a35c4a2891911e9253044c5964d17d6468c7f08c17193e3f6c65992b119e243844c490eb130e2f5494d98492eb25f5495c815d02b645bcc9386d112fe20bc9a383c121fa35fc4638d9d10920c341b5909d26b2418ca1e93a931e645dc993931b1ea638e47b098ceb1e7261c0ad906322de262412883c121d633c4bba98f32b6a2e1c7c5903b29a65c8cb0c8cf92f7e4b0496292cb212a4a548b28d932d5255ecc108d2f1a1a517c16f97511a094f4685783570a6e3d244c3916f131209444c599270da225fc41793470782231cb2690af249244741a793d122ee06c49db998524b644fc1ca961d2bfd4f46c938f49130e262c1e09249216a35c4a288cf1182e5934a608bd525366124bac97d522de262412886d112fe20bc9a390fd1afe46445f591a31fc2327c7ed8cb3256243848758d9d27a23d244c38989223a649c4c583c1249242d46b8945119e2305cb2694c117aa4a6cc2497592faa094436890fd1afe46445f591a31fc2327c7ed8cb3256243846ce897f08ca17f47b38f49131659342fe897f08ca51444c48987324e1b441e090fd1afe4644a608beb23463f8460b8c9f1fb632cc9588cf121c243ac6ce819f27025dd404f95b71eb634bc76c8d050d7224f4859979b2b4d3d9e7b381a5072a605c8ef977524b62e1c04f95b716363d6c49f8fd31a5e5e6cb9195430d7242ccad34f6792fe3d244c5964d22de4c9c3398669130e649c1e090af069e14dc4c482510da220bc9a388c723ea58747b3955b2bfe432c89f915b10d22224a3d53d1afce17ec9de95cf1a0a44fc76c93d11a5e027c8ef5751851648b2c93cf49131659344c383c112fe1b74c93914922ee5d442c99327105e4d1cafc57519e92261c4c583c1324e45248bb86dd131209446599451193e59346ce897f2afa35c46bf8537118e20bc9a39432abf3231cca65433aa3616442c79433061a0c3c83195f91c4634145ce9750a86751444c482511e92261c4c583c1118e14dcabe8d7f1ae24524b268c9f196636744bf8e352bfe1a64b8693f7173a3414ba8551ba64e546c4249432aa3742c471a893f2bfe1a7cbc1583992661194c1c85fd2f363d3ac93c6dd12fe3d244c5882f268e45bcb2688c7324e413c1b788432a361a94c7f551b926614dc4c482512a360ab47cf93a92f0644ecc6389ff25ee40eca2a9230b24f51444638f49182e262cb2694c1130e2f5494d98492eb2056c0ae92ed1a5e1b744bf882f268e26248758cf117d6468c7f08c9f1fb60f04c9388491cca0c0cb8b93eb1eaa4ea46828471127a4ef4711979b23ce3d4ac93d451118e42d48c88f492982262cb268beb23463f8460b8c9f1fb632cc9588cf121c22624875898717aa4a6cc2497592faa4ae40ad815d25da34bc36e897f105e4d1c8b783c11b3a35c495f992722ee06e40d89327163653249698d71118e42d412890eb1eda0e5492d9749127e35fcbc199851db25c5c34f88d311a222049eb8d04a5a74b4c19e8b871fa65c8cb0c8cf92f7e55eca9692cb212a4a548b28d931d0e5aa2969c97f1e92262cb269327263635c44c38989223a51444638537216a305ca608bd525366124bac825123222fac8d18fe1193e3f6c65992b107823674b0e92d32ab657fc8a38869309e44fc5838d7f330a38fc46988d111024f5caaf54c9a8a246447a494c1131659345f591a31fc2305c64f8fdb19664ac467890e1131243ac4c383c11b3a25fc91f8f271afe5324bf35927a8a246447a494c1131659345f591a31fc2305c64f8fdb19664ac467890e1131243ac4c38bd525366124bac97d502b605749768d2f0dba35c44638537216a25fc417934722de09441e08d9d324e262412890eb130e) (q (ReplayFast.packedGroup 6 0x4b2c7f190b52a8155be9609823258f35fc9635543993e32cc8c895431b1a22b46c754e9a9d233e2c9ac97f1ea664d423395b92ade41fa7a4cd7525ba42d46c8588f8d46231cc4754f9996653e280bd0b52a595ece27797b2a883210c48b859312665102a11c6d12846212480b8f49130e66344c0897f13160f04b26830d061e51448318f55007e58ac49091f7105e51bc9a3931b267547de4c391f722de45d2a28c30d061e5142a11cf49130e508c1e0898aa8471b447a4998d284626044c381a12bae405c4bf94c10b262024bfc95331dda4524464917727224c9cca657f9a02e3d24cc6898129821dcc4c381a12bae164c404897f105e5fe49a3959d330553067a4998d1316405c4c389810342530489895331dda082c8a490992aaa23244049063222a1a8cba295ff24f248cc0909210a9833d2460b94c1331a2e244c08b1b1fa6261c0d095d72a263c74c2497592846327ca638d9d1316405c65991912d1e611c404975f1e926634a11897f105e4d1c80b88092322305ca608b8913022c6c7e989870342575ca898f1d30925d6464f94c719665a3cc238d9d22de578c6b889210d4642d49de9671229e21b4a27887710fa51ea9decd7f277a405c7a4998d0d4624848b7898b1302261c0d095d712fe027cbbd91f724ce49249ea9420a77b34bcaa18767277a661c83b575faebe4264697961f2ff249f46bf8d71216a550cbee8bd517bd508e4c5898728462602a28d451130d5f8e41784912fc5405e3689016a847508cba79149024a45ea80bd017109226241288f49130e66344c081a112fe262c1e0964d06060c341878d7f1ae25dd483197612b3a42d48b9916f02ba54cc9939191105e5c3c9a38d2f05be5dec77c943d02565a547ec50179e92261c80b83c11315405e4c482511e92261ccc68981034225fcaeb90172fae025cadb925d1266164c421973723922454ad5898b22626604a998eed302e0d64a808e4307220cf48bb8393274e51b47ba978305e257d415197c903ba08bc11490e3245239647d75737b31a26047a48987202e497442197d7012e262412881a1073a0e641bb83672292390c48a898b33023bb4c0b9965067a5cdc7ba946d0d4a48b4ae080ad24f25ddc0909232a4bb3d244c38989202e66344c0825124ba33c47a48c17298266345c4898116363f4c78e89870342575cc2497592a2626245ea8bdf2fba56ec87097d7216a35c488e809f1a5e405cadb8097206635fc875839d1316367489899812a66523c77698172a02390c64f833d215a45dc8358f7528da0bc476c8d05045662ccb84525daa664972bebcf49130e405ccc68981034254cc84c50179e9266344c089870342575c8198d7f12fe464480b809f1a5e20bc9a397d70b2635c485a970f229245dccc1d32733055c3e6ce8cf11e92305ca60998d1712260458d8fd31e3a261c0d095d730925d64a89988b21c232cc4c490eb27f2578ca118bd52f8a586464f92b919f25c3c95f97bf258a5e2abebcf49130e027c6978cf1182e5304cc68b8913022c6c7e98f1d0342575cc2497592a26622c87091a317d635fc4c490eb27f22f545ef97dd2f8a4ae46b890b5257e4b146ce92cb1fc64a545ce91652fae364cb9a96a924f655ec654986b338d405e7a4998d1302261c0d095d7206635fc4bf90992b3a20bc8b78bd5264e4d1ccc18cf11e92305ca60998d1712260458d8fd31e3a261c0d095d730925d64a89988b21c2262487595e32f8a4ae485c919119664fe46b88d9d2846327cb0c8cf92f7e5c3c80b50339e92261c81983c1131540ce7a48987074240cc1ae81e91ebe613cb3a80972ca959d6b3880f32cea59fc18f570fa3462fac96c970f2b6649ea7afcf49130e3d7c1e0898a9ebf3d244c3998d130240cc0d09533213140ce7a4898720660f044c5503392fe3d244c39033013e20bc9a3809b331a26040d095d71ae259c4c27914f2e2e66ec9ba93a91ebe24cc2c994eb28f660e444a88912d813d7e4bf8f49331a26044c381a12bae11947af95fb2ce242d46788cb32322305ca608b8916363f4ca8992b121c23c74c24975923462fac69783a11312094487593f92de23e0c5ea97c525724afc5ce97d72e6a49ec654986b19f25efcabd952d2ad6079c4c4898103420134a6c81d3043a085c73194e1238654bc8189279242622b4722556b993e60c496c956b1aea5d4c6c9916d1b224b7496d921b25ae2c1c682993f2222113c3d6923ca0673d244c390330782262a819cf49130e66344c09033036a45dc0d0897f213245bc993882f268e59c4c27914f26e951468319172add320bc24896e8b31b627c3688f49130e262c1e0998d229245dc4c4825128a259344bf94e30b264c9cc938849061a0c3c1ba836d30265d84831994b144e14dc84c946726ea51dc208903b1d8647f2c93c98b1e92261c1e099271dda23244bf998d229245dcb2694e30b264c9ca28902b2836406481495af0822107438888050a6e245442192372bd956bec938f49130e262c1e08eed119225fccc6914922ee59342c993273299538e7a4898713160f04cc69149163645dcc93898929c634bc12890eb19e20d64a60964d17d6468c7f08c1728a2327c7ed8d9d12fe55f46b88d7f216a14dc46395af1316649c10582111e92261c1e0998d131209444638537216a55f46bf8d7122922c6c8bb94e31a5e) (ReplayFast.packedGroup 6 0x5292ac9c6b912fa192c4bf914510663bd4ac9901f11aa1b7474e991b1ea564d674c8ea13269540e94389852a0626144c18987078a262c4bf919d294256d4a0a80a5014642748494ef592fa1d2480c91111de9424e4be95b9101e4ddc849519da50e26144be984512fa4a1c4bf919d2ea95e062c989332f02506ac22c59332615d564c29755250e2fac8c88cb3182e327c582929913062e747ae8f1d254a3f6c95898492eb25a3cc238b1b12fa25fca548f8f2b225f74b0c8ca72f724b84c228d7f1a0a25f44bf94a91b3a468c5ce8983130e0f1460b8d711ee2510485a92c121d633c49628cf9280e3434b548d9327e650446ba90df25ae60c493d8bd5331961164c383c504c6262c18183a1072244544c1923f119264444c2897d250e164cc229036a5b735d496d975325ba3d2480b8d9527e561168d395b51c4a61148224f71931211547b8528792fa4a1cae19915130a52944c155c3ab860efc4c54e9d9d3a25f44bf9195091e4e34333866f103a1b9c40b86e3337d61b698d8f5330da646aae1c97d130a260c94397552b86262cc7196f92d1a0964b6550759ae241d2b65c93d0b1a192cb65943532f64502b65d00d22493f2649e8fc92d964502c71c64b13065a3412c99112ce21634bec98e321fa66ec8d38ecf0fb2422a84bc98325322e747ae8bd517bd570e4c29287294a260abd8cbd531e941bea528982a50f25f4943880f0da241bc4bf5287982e261c4be83c5250e2604c47898313120964bd890f3014602944c583a52b855ec64be97551302623c4c48cf11966464464f8b0525322e1ca698f1d254a3f6c95890e1163626145ce8f8f1c565ac4bac97d528a225fc7e186591ae25f74b0c8cf92f7e4b046ce97b1258e501c419893d08e21ae440786d10922595c7118781212e5e5488988491ffa0b5492457b1931625f4c47898904b255f2943d28713165ec44c383c5250e26245ea964d25324a6c6ce8cf11ae2305cbaa91911966261464f8beb23463f847ed92b121c2464c4c3898b250e262412c83c52af9464ec2497592faa5144bee961919f25efc96092c713062e749fc8f8f2e6a49ecc1892d923255ec64c48987078a0964a728e1d061a60b44c15193a1d66082a03cd0521d6501a943c98b250e5d544be919312fe1244bd85287930e0f1413194e51c3a0c34c168982a327262c6ce897f130e0f14131957d160a25f4c478b89295234148c88cb3182e327c94c94d31e3a4a947ed92b133565d64b47984717d635c44c18b9d27f22c6c8c99287194e5864bdc98312add5d56baa898512424584bed897d0c96206422a900b093a5bd43b38e232b065a1c3de95c8a01752944c15161aeaa26148b08981248a25fa8b0d75522c2402c4be959b12fd402e8b0898712fa5d5440c898508aa0f144bf87670922513449086a32016560a8b0c98b130a5d548b08921130e0f044be8455130663f40da949f2b6a602caa5852f30663f44ad8997cae835d04490898712fa1154a4f95b5301663c4aa591110a5e504a8b0c98522c25104baa5161aeaa25f48b098ef2eaa45844be8985131643fc248897ea1ff4e0c87f8980b1df566c4bf5161931626148b083c131de261a8b0d755130a45849c18b89130241b4697898b12fa20647d69738b1df52944c157399b3a327c5f5929923463f84a698f1d33564aa44c18b9d27f252949489739182e63bcbee8d71298e329ca0596772f724afc963957b25c25ef4775927a9f5b49f47d6516192fa12444bf506d93165d544c2897d20da45844c15835b2ca60d28b0c20d077e24844be8359294a492c90f96953236261c424830d12fe4584abb8e24a0db12444bf537ba6f625f2baac97f12fa5d54407849120d9593e95f8cf9258e5efcabd50ad877e265c856964ea9b70b64a6d4e739c463edc84696871ce5471e1c9839b238d536ea6d976b132d593e16e81a32c9d5d564bf898b13125d541df825913060d64106898512fa53b490f907b23624dfcc4a969510920c34c169577228a5294b01880f271a4dd498d994b1c720e6c34c91d520fe562a83dc98313160efc4be975529da262412c8359041a26144c391452d2a42bc4249924a3ab25f44c091d5089241eac92c97d101e0e949c6994b26e953b6adc848f28294dee207939926f653b284ccff51ea55d564c4898b12fa203c4c2898312fe0efc90f8359041a09644be9755215e5a54c8d8849061a55dc248944d1c4a3ff49bb8f5326ea4c6c29a994b10d224fc34c97830b665b3cb8656d9aa9a423287fc3bf21fe08344be898306b2492c90f920332360c344bf898306b224f4baa84712aee3ff4a43853d2db242640849925105650a2b6cc49d2df25b6283cc97d089241e27e1cfc313014ba696c92e8af7f43acbdf5451a1d64ae283ad3c5304241d28a0c8ab22813dc64c487731ee159364be897f29522c6c5828bdf1fba260a849c97d0da20b549339036af134acc3709788a12f2604463897d08263fd4c29909726361a7c8499100aadf4b84ab75075a5824b1aa08cd7f216a504283ed07d20ea6232cc6cb0516363e3c766519d8922393a9cfc6dd273d61168bb9844aecb13c4bb2590f8f12595a74bc6651d2d41ee83d897cab2f565cc874e8da5364a92747ce8f1d1a126c8ce501b8936406a83fc2ef05b20b5a80dc49720353e3e5828f8f12f955066ba9753202e)))) (q (q (ReplayFast.packedGroup 6 0x5be4cd690572b261b74cb3c849249164967f3849d12f9400e7f3897d130a422c943898b093a614c4bf914512fe0834aa8897d2d1a09641d29003101e5684424938d324a4c6c513996713055e0e1ac991ab2cf0d64cb3508b930a3f9ca528982b25764ac4be58539fce4a1c4a9897d30a626148458fe72f06260cb7c906f04b24a1caa896caa1173f9c943955112fa260c8a79911201a1f848455783930a3f9ca528982a0df26144be968d20de3f9ac29cfe7130a262c9439853130a3f9ca528982b0a755444be849d12fe24f4106858d12fa192c335898306b2646c40798532f053f9e94389851fce4d3c47988f711d225f429a95ed1e023bec4fc9256a69f25f47f3934f21ce25fa9a7c985250e4d3c4c5955112fe261c4c194a1282a56d405280a3213a424a9a7c985269e3f9cc22897ca51f4a3c9cc8f52a69f26149438fe711ea25f44bf93cb11da23cc47b88e92aa24e749a7880f0922441c9c6852f263657b29a7c97d101e25f44c2897f269e12449c6534f92fa261494395511fce23a447b88ed12fe4e7447988f5269e1024b6d534f9ea64f2c9a78f4f0a5e22a4af6539da73a45dcb7057b3889e5eca7f3c98512fa203c7f389810cb255f44c39287118e14dcb7d93832a763fd44c49551327a0e9412888492b424d82abec98512fa203c7f389810826196483c957d13164e2494389832aa225fc238924506061b44cae95cd2f3549164c58fe713024e2460b8c9f160a4a645c394d31e3a4a947ed898530925d64a63897f248a33c4870897d173a4a4458d8e2b2fba41aca288ca709225134a9d880f0cb23fd4abe84711056104c83c92871f8636744c188c71ae22fac4c39551127a388cbca8ffd09b24dd469792bf258e55ecbdf8cf92f7a5c7c9ff98a720b63e7a9bad5510fe6029405182d526ea632484e9634aafb262c7f3898127124a1c4c28d9d173a305c5c395511a0a0944875957d12fa203c64f8b052532534c78e92a51fb66124bac94c7313e33c487092b7216a35fc94888c71ae22fac209865912fe2c6c2488e2b1fea5f74653906b1db241d46978d0d0fe633e4a1897bd314e5c7a9c4d287130a25f44c493890fda4e0a9bac0a501465dfabcdc97d092251344079671229e1b44b8b93a92f363d3c204944b0e2213bc27a911126ea5cec779891b123e3cdcb4194869fcf260c60b8c9f160a4a644be89851fce5a344c58fe117aa3a347ed929b2c9a5ac4bac94c7250e09441d295a12aa2261ca72830d061e4d048f9897f1ae21244a2694a91636203c9fc94a1305a56d4697937726364dd46ce95ed118e14d45c497892d2633c482190e120d6329ca2892bf258e55ecbdf8cf92f7a2e749404fe19fce25f44c292872aa2262c9a0968d21d635c44bf94a91636305c64f8b0525322fac8d18fe113062e747ed93f91fba3c74bd895432eb25f74a638ca7281659dc7c797cb2ede327c4c28c17131625f44bf8b1b09225134943955126823f9cb468b052952260c7ee95432fba329c5f58b9d1f1e5f2c8d192991fc23f6c78e97b12eb2531ca0596771ae20d6494489872aa225fc4be89831c865a344158491289a62549e0921f2e824e2a944cd2f1b3a4a24aa68491101e1d9c95986a31242628c36e9807108e659a944ccf120d6593abb7d76f306232cca288cfb23225efc9608d9d258e608496c8cf1313e2e245ea9288ac9f5144b274f8f9f1e468c4be897f29522c6c60b8b0524f62f547665741861a55dc7fe4fe79306305c64f8b0525323f9c4c5974117aa3a347ed929b2c9a5ac4bac94c7250e09441d295a12aa2261c4be8985268247cc87590b51afe3674a6d8d2f1a0a35c44bf8491289a203c9fc94a12b6a4ddc98d93752bda231c29a8b891ea65a4c8218ca7281659dc76c906b19e23e7c3c990ecae83260c60b8c9f130a468c582929917d63f847ed8fe721d625f4943955113164d0485a8d7f1b3a536c6978d051ae225fca548b1b1fba3c74bd89759298e550cbee8ca7281659dc76c8985182e25f458d8b0512fe52a47ee92991e3a5ec4bac91a317d6327c653906b281633c4bb7989f24f62e245ea8fe4aa872f545ef4fe792fa2614943955113164d046bf8d9d29b634bc4bf8491289a52a458d8987182e327c5829299131233bc9c4989f0d4624843bb8b8929a63f9c78e96b1254a4aa4bac94c721c2550cbee91f32aea260c4be84912e81550e4c489210d4633bc85a8d051ae2327c83595431db260d4a7390aaa6830c0cabe973d2681536e4c2897f12fa1244a26880f130e262c94395510fde1f9c3f982632712536ccab91c720060e9470e91f3061a5684bdd9577209a38940db937726364dd4af696950a6a2354c6e9420a9b7260c9439551182e34144c582632afa26144be87ef271243ac5ea8d9d17d65934bee91a325324a6cb589759193e329ca058e8d1fb6531cb3b92b7216a35fc6b89502b1bb6374a6d9862b12b098caa8820d06b24f0490f82f331ba6254b4a8849061a55dc16b834126ea0b64c3795a0aa0725f44bf94a91636341464f8b05173a663493d97cb25c24b0496292cb1fc64a548b28d932d52501cc118cf9219e540c6785053927a1a7cab8914d0a7e6672a81d2451711387e42189150b2624cc70f5287a50e25f4a8190e712fd469e368880f2b0e45048d396d720a640daa81c97d250e2614a8189832c66) (q (ReplayFast.packedGroup 6 0x5f6c5ea8e8d1fb64ac44c2815525366124bac968f308e262487592b719e25f546ce9657139225f49cf90751a1a33e4b0c90972fb94e7e6ce898b02b605744e4916f2d760c0c8a7939f1a5e613c40794412cca42a4227961922aa578a770c983173a3b82bc2c44f2f0a404ab2bc98b2cae26144be97db2f0223d4b9e898702aa45bcc98904f11d223cc476838302b605744e4897f21ce4f2c97692672e2e1f9c8d3944113f244aab2bc9872e7a5f6c4be815b02ba27244bf90e72d76260abc0c98b2f1e1b444be880f2fb6413cb9e898702aa24cc1c1815b02ba27244c2916f12fe439cbc09657092220bcc8792ed11d64e3492493371d42113c895d12b28f55f6ebf68984a8831b4481b57d98da24192bc7d78f2e7a2614bec897d130219648b79898af1f5e3cbec898528825f6c4be864b08aa2064b9e916f093a5bd44909818af1f2614a2094a513055106a20898aa65b1154490932d2f1d5106b9e8987288205547f397d90d462614b9e8155131a245c0a98151237e27144c183590792210cb4a92fb272a6524bec86a3130a263448b897d08aa2064b9e916f0fea40748a68fd11f2624fcbc79330b2935f644c2973d02aa263448b916f0ee66522a20d73d130e51040ae815b237e55041e6898306b226144be97d912421a8cbb9969517125954aff852f2db2261caa0973d288205740ad96552b423c72b6ccd2f229a5684b6c9738acab0f34b2a5441afda2612aa0d73d130e25f44c297d92a8205740ad91bf0782260c1ac89210d465a54bb98b8928825cf44c297d92a82056c0ae83c12ca95106a2095ff0a5e3c74697914d26fe5ce4424999c9e3b2614bec8921130e0f044c183592e7a05740ad91bf2d2a1a8caff852f12fa3c74bbf924b1eaa2124cce4f1d930a5f6449089870782260c1ac973d02ba056c8df96950d4657fc29790b51afe35c460b9299173a3d7478e99ab2eb25c8c64f8ca728164a947ed94c72cee2f548d18beb12fa5ee48a68fd11b3a540aaa0d44113195f66bec898aaccb2624783945119e233e4a038f7b1a0a59946b89540afb325f4bec898722625a1c88683bf2aa26452886d1312fb2261cb4389852e7a25f488686dd041a4464aa292a12fb244c4b438983221a1b74b9e911912fa261c24e89850c96203c9bd900d229e59c49f68f88a5434fb4950510dad0e260c886898512fa5f644c396f9226225fc4158fcaa2635f644c28987294a260abecd6872fb25cf44e4815b02ba46fc4c183592d2a26144be815522622124181909d20a6015c49e944d12fd44c6b9e815d02b627248df9131130551364c2973d22de25f4248944d08e2493abecd6872e7a26248758d05130a055494c8bd5253661246788c9f2fb22e1ca6989832cc6529460b9723194e41ac64f92992e7a2f54746898502aa4a6cc2492a9170e534cb3194c721c24adc4c191a302b605748df8beb13923674886937f070641d46868cf92f7a663493d57d993125a1cad08d712e7a27248758d05193e4a645ea8e8d130a055494d98492552468c5f58cf113062e74a528f5d182e5c8cb318ca7298e502c87092b7216a5f64b9e89c902b605748df910cafb335fc6ce9502ab435cf40ae815b13920e0c8df9131130555fe4c688432afd5a1ebf689849e0f341487593c49fcb2c144be897f163652a47f2598d973a260c4be897f29526632770d3f91dc1593e4c48cf12c9d66b627894de9deb3bd4cd6573dae7a261283ed07d1e9d3a3e4c68e8f1e0d4a1e248897eb11312444bf573dae7a2634421891531113f9e4c6897d21ce25fabf6c98d122a5fb2bb2d76512fd5ecebd9897ca83316342fd853d28315cf64c2973d12fa3f9c94396872b425f64b46955112a642c449f83a513065be42c6935d1f921884b3657d9ad1a5544325858d04a25f64a1a55a1930a25f4943898b2d0e5a34b9e853510920c0c45595ed04a2568449f9140a7db163449e93ed12fd5a1e4c28fe7294a260ab67ce2312fa203c325844f2d9e5a1c7db988d21195cf64c28fe712fa203c9438a0d12a2252cb9e992b2116260cb7c8edf130a25f47f3864b250e262c4c1955121162834407835932ca26149438fe72116388c4be8a0d101e192c22794fb1dba5b3cb438f8ab2cb659442489831fce4a1c4c58359130a25f4325955121165cf4950880f141a25444a5992b2d1a254cc2986dd2d2a38e4b398449220e14bcaf691152175614e7f3928730a6262c4c1897d130a5cf4b7c864b2aa2422c4078a0d26f63d4cbc195710f661edc87b55719092260c4c583592ae2584c11b8f9f31021eacaa75965b2ca42bc36e937b1ea61a7cb8b914d108e39cc4bf4edfa24a1b4441486b929f63b7c76e85090a0e607480752a1927a25f44078a0d12a2252cc9589832df24a844be864b2a9a2834407914510924cac3689965081250c28a2d1452e32260c4be954d127a262c4078f530d3e5e0cab886b10dba14fc92884092db54a8689286d110521ae4a7d8edf0bfa142428392a1201d50c6a18928ea28b45144bf571992fa55342c6880f141a25444a5992b0c964decb7a91070a5e5c6429f95ed0c4216f4c08573d92fa2614845968d250e55447f3895313160c0cb9e508b9fce2614a528982b0a74a1c7f3895330a6261494395511fce262c845897d2d1a09648089003324a564e35c897d0c9625fc4198ef51306) (ReplayFast.packedGroup 6 0x448a7e2c97d308e23dc47d86db1f89611e8279610b177262c74c837302ba056c8039630a133666492f51919a0a43ac8c853a3930225f440793a321313af64c08ebd1d6a1034c5d5191a322611ac9cccb32e5a64e2988c97d08aa4c44490946f2e1a549abc2c97d1ea64444bc2585b92fa164c48a985b1e855db629b897d0cb221ac9b0931b081a512aa74ccb329d14ba6974976d30f64a4c84a98d71b2235c49fa4e9f9d3e64d2c9cd19132715ad687596b49ef755ec7bd92c525964254b54987b25293d2e7a58f4728913d7694c8f5d13054a5e6c992969d17364c745587b9b2661eaa05cca928154b2e6ce92caa527367494950e1a1c24aeac23d847256d5ad6b5a92b8a2cf459ca7c57e3afc625fab74d6e912fd52d6a5a8984a2bf167c8af4e919d2266d2710ce211c314a2e7ee8b9d25165644bc68982a54f4a9cc45547fac7a622abc6d78d28fe525ab53cfb710525a9c3fb4fdd9fba260a83cc97d0cb2104c4079078a893512441392349d3325f474c97db2e7a2564c8a9633077e262ab19d7db12fa3a64b19898cae7b262cb9e8e9b2f1e3bd44be89851d325a3429a88ab04a257b472588492a6d392eb46825122de392ca215537927a4502bc7ce9912fa5f6cb19898c9deb262c4c1897d2fb63bd44c296f912fe1b44bc74ef592fa5f6c77a898d1d3254dc4c189852ce2453cb8b8f9d23293bd64be8e992c665f6abc7d78f1d321ae44be89852fb6192c2478ef49d37262c74d8e992fb625f4c88953792b20efcc8a5911b2221b444be97db130a260cb7c864b1d3224f4bc7973d22de52d44149537224a407c9ae943512363a5ac88ce9b130625f44c297db3222453c74c893d206e24f4a0c897ea06f203c24e903721525eacb674e9b92fa3a64bed963313193a664c297db294a260aaf6d6710606392caf657db9b3a2614b9e89872fb6055474c85fb1d3e3a6cc27978f232232cc60b8c9f25322f547468fdb25624a6cc2497592d1e611c8d18beb02b605744e4916f12fa260c5ce8f5d2e46329cb0c92ab2e26327cbc78cb3182e2614b9e89872fb6055494c8bd525366124bac968f13062e747ae97232c32329c9558d9d1d32613c8c88e8d1fb64ac4c23815b02ba27248b7897d0d7224f4ce2853d13164bb4b5d914132ce589ace2cd2f338a24f429e86b9130664c4b63944311565cec48f891b027e593c78186d122ee59c488288a323123cc47a29954ac9f35c4b27571393022e1c209865927fe14c4b899291226e2624678973528a233e493d97bf30621ae429e893d338a42e4841898113164bb4b5d88c721422264cb39100a10734bc40786d1105255ec97490831ef64f7c8b29177222a260429886590826262c4c1830321fa0d4c91f88c920465d5cb838f032302441418e91891c6e415c7f78f4522fa49828b2cd7f2eda364c8b295bd11d2412a74cd84f2e7a26148b7897d1d321b449964e998da233c474c901912fa5f64678978f130a5cf44c397db02aa305c5ea964d2fba586467c897d12fe52a474c90192736613c40790652b0e2e2487c97d4afb35f644c0532d9032561c9964e99a7365e3cb9e97db130a613c4be916f1d323a84a5a90f922a619644c08b892bc6586467c97d5af1e46446598c17193e2c1494c89872e7a5f6c5ea8e8d1fb64ac44c2815525366124bac968f308e613c4be968d2faa51446b897bf258236748d18beb02b605744e48b1b257e433c4c18d2f25b25aecc1092c6a737613cbc7973d2fb60e0c4c3898502aa25f44e4916f27361b448cc539b922a45fc49a844f0bfa52d49cd92572b6a45dc29791df2b7241f44bf883309de5b528ccc80f105240dcac39198a96b113ca5a52bfaf1e305c4c2973d130e5f6c0aa8b0525322f5494d98492eb25f54c27897d2d1a5efcabd91911966327c7468fdb25625a3cc2394511ae24afc8d18beb139225fc58d94a913062e7486793f92c0e4ba496d584f993e5e3c6598c17130a5cf44c397db02aa4a645ea929b30925d64b47984f170e534cb919619194e4b848c88e8d1fb64ac4c2397b912fa260432c96571a0a468c5f589c922de35c4c4792c1173a2624678929104a243ac67c8d0d280e4e7c9ff943527fa5cd488a952d24f660c496b90df1aea5d4c6c9916d2b7a50448b297491b354e7e4be984f13025e3cc478989193e32cc60b89852e7a261cbed815525322f5494d98492eb25a3c5c394d32e46586465392e119e233e4a03898323223a347ed92b1308e5ee46b892c12556595c4e48d9d273e4b1ac27c97d309e261c6ce96572f1e46446598c17193e4a64b9e97db17aa3a347ed92b1130a055494d98492eb25a3cc2389c922de35c4c4795e3194e5864bdc92e125826024c118982b01334bcabd92c713061b44351892108aa20644c5923f229e602485492570a5e3de4b37897eb047305c4c2973d130e5f6c0aa929917aa4a6cc2497592f1e46446598c9f1d1a3f6c958968f308e25f4c27988f2bc65ee46b89619194e4b849608b891b3a595c68291a317d6056c0ae89c92d764b1cc1198311dc249eac27d84f1a0a5e3c8c88cb3182e327c94c89872e7a5f6c5ea8e8d1fb64ac44c2815525366124bac968f308e262487592b719e25f541288d9d1316595c4e4916f12fa510c88a974920ea343467c9619212e5f72c27c9831a0a5e3c8c88cb3182e327c94c89872e7a))) (q (ReplayFast.packedGroup 6 0x62d485a8d71074a47ccca596fd089e4c6cb6f82071a5e4402b6fc98b130a260ca5289870782627c12891f3074a652c74c897d311225fc417976531165bf4227931b26e65e1c8c28d7f2ee633c460b8b0525322f5494d8b8729a663d4bac8b1b2952525c8d1966b2f8a3c1cb1e95bb1a0a43acc5a90b51ae21964b6f9367061a0c3c70f90e0b2632fac7f2927b29d2501cb54987b1d163f8c94a85931c3e64c448a884330b644d49bc88d311a23d4c46285ff278e60bcb4e8f21100e3d2a870d82d1e4734bc7bd56df92fe26144c58983294a261c1e0989f04a20e94ca591f312fa6224c458537327a499cb6f8f23222254eabc3ce99130a260ca52898713160f04bc38983130a5294c45897f21c233c4682989f21d6305c582929917aa4a6c58d897d29523f74b1e98f52eb25b5cb9195bb316a3a644c58987078205740ad90071e5e514c6bf865922de52d4248834304a242d46b897c5105e4d9c78397651c3e5bac7bd93a91ea65aac6978f8b1ec20c3484e836b2aee40ecafb56d793062614a52988b12fe43846788c17160a4a645ea929b163625f4a548fdd31ea5d64248989f21d642d46b886591316261c1e08d051d32468cb6b86dd040e0804697947f105e62d4bb291851afe43944c1898b130a52944c38e990782622cc4f96d7230a35fc4be820112fe1244417976521c233c468290eb182e2c1494c8bd525362c6ca548fdd31ea51fcc5a82071a5e468cbac8251216a35c41d291f332964a2cb7e966b089e5f1498d8f07220143965f593a52cd65f147838f7b0b26387c48a90e5226a234c468881322a144067bd89330b2644042e99134adaf26144c194a513163a644c383c12f0e260c4c294a5311625fc8708cf11a0a627c8758c17160a4a645ea929b163625f4a548fdd2c7a63d4bac91a304a25b5c5f593a52cd656ecc5a898b1d320d0c4c383c1286e35fc7218491255e42d46b886592f8a20bc9b38f072eca387cc6d96ab2cf23dec186830f06ae34bc16d957728d661bcb2e90acadaf3a644c5898707823cbc1a1943712fa25fc2488985074a652cb7e844f2cf2235441796eb2eca4ea4b6b85df22693f164c28e9906da3f14a178eaea1c35dcc4be589fb1162614c4f8988b11726144c194a513163a644c0898707825e1c74c89851306529460b929917aa4a6c5c494d32c7a63d4bac988b074a468c5f593a52cd656ec8708fe524f6502c8c890b51ae20e846bf898113160d0c4c383c132723c1c8bb82071a5e3dec4218375122a3c9c7735177a1c22614c4583a52346260ca528c1717d62e245ea8fe524f64a6494d94d331ea5d649d2966b281664e4783897f105e3a64b1e95bb232225f424890b51ae20e846bf893f1302262c1a1898707823cbc9b396f722ee481cc5d8375209a3decbf28d2ea1c326144c194a5182e4a645ea929b1712534cb1e98f52eb2622c1d291a317d64e94b3595bb074226044c58e99130e0f047f2927b2f0e25f44bf89851312202c67790b51ae235fc4c594a5130e341474c97c529d2438468692a329be1b741038d2f21ca3deaa6fc97d12fe12444c2892113163a641a18f2f26ce537ac45c98b1d3226044c28983294a261c1e09787130a260ca528c17160a4a645ea929b1712534cc7a97592c7a622c659898113163a644c3897d1ae242d4b6e97a3040e34bc85883031afe25fc58d94a9292e497cc0d91912ec6610cc9c8f0721ce3dea858c9851316260ca52898707825b741288e992f4608241028f91329626041a190b11e4e579a773ce99130a260ca528c17160a4a645ea929b1712534cc7a97592c7a622c4be897f29522c6ca4b925f1966606c8c88d7f1316261cc4482071a5e43ac85a8d711a0a579ca6f8f7b19e23b9aaf3c84312fa262c4c18985294a261c1e08e99041208147c8988912fe20bcbb291852dd2579c70f57a3adba42d46b889851306529460b929917aa4a6c5c494d331ea5d64b1e988b1966468c4c0898b1d320d0c4c383c112fa50dc79793671afe5bacbd181552bc605745f5981b23225cec1c1909d1eaa25fc7f28491105e49ecbb2993927523c1c98892c119e24b14a7494072d524a5c7f1987b25295e8e4c589811d320d0c4c28983294a261c1e094371afe4d9c79796dd255e094485a8d71182e2c1494c8bd525362e24a6998f52eb258f4c458cb312fa6224721994b2f460c34187897f163652a4417949724be5d94c0d919129be33c4be28f072cf25ba4af38e1f22363dec1c98d2f23ea0b6cbf1573b9d3226144c194a5131626044c383c12d555f8eabb946aadd325fc4be867312765bdaaf3c97f105e5bac4c2897d2b6a197c8f091772bce5ba4bf196f70a6a5cec2ee892b10d63cd4c2554dfadd626144be897f105e5d949d4845529bd5e8e4c18985294a262c4c383c12d563a62b6ed0b51ae226144c194a5182e2c1494c8bd525362e24a6998f52eb258f4c45898b130e0f046828e9912fa262467789212dba081c10482051a5e3e44c4497a30ee649f4bd08d7f109225fc58d94a9105e525c92f97652f8a43847bd93c51a3642ac3c89574adbb26144c194a51316261c74c898106860f049b38f2f286e5bac4c28989124225f422a988912fe20bcbb293a929bd5e8e4c4897d1016262c74c97a312fd537e98886db083e537c39f84f509de4444b6e96d70a6a3ccc49d892b225e) (q (ReplayFast.packedGroup 6 0x3b2e4be898b1d965bec181988b130a260c7ab96f933293d5e7ab8b871d324d9c4c5897f173a2c1494c8bd525362c6c4be94a91fba63d44c1928b1d965bec187968d04123fbc1038d2f200e1b744c292910a6e19641818d7f1092055465990b51ae24ec46788c1728fe5d6492f97c530365dc48278f7b25022ebc9ff90bb222a640446393a29eaf3a649b3988b10521ae44c58983036a3b2c18790071eae25f4b7d832b040e1b744c292910cb20c0c42491890e76668c46995d7337256b4a8f810b23021504ad28fb72e865a9cb948fa90c5e252c40390b7232a56047c555d7a6ce622c414897d130a262c765830325220cac35c9189130606d40aa95d71d3e042c8c0931b12fe4d9cc4588290dba4d1a98dd31b127a56fa8c4c98323125be4717810b2bad4d9e9b38983036a25f4b7d8985252214dc76598bd11aa234c46896952dce525c4be898525221964b46898b0a6e611c76583031092564c455886b222a5d9aac9d5933115525e4c2897d25221964b46898b0a6e62f446a96951d964d9cb7d8983036a234c46896e7308e2e745828b1b170e2f544bf94a9292e4a6494d94d331ea0c0c6bf830f061a622c35c8cb3216a35c49d88cf1182e60b4a3f975924be34bcbe2981b1ef64a049ff893d2f675eccc365847930a622c78298471ccd5b9e4bf897d0cb2622c41486b9081a5b9c27891fd28963af42c18813100e4d947a09180b17b25f4c4586b910523b2c424898b06065becc5e979d1d094d9e4c18e9913160d0c9b3897d1d960c0cc4588290d722614ccc96f920ad6666765898b06064a4474c834326ce260c0da988b2bae042cccc97a92f816666c4588290d72415a948cb0525322f54746929b1712534cc7a89851302260c9fc8b9d25226664c6892a713163b2c957897d2b6a0c3cb468e9904123fbc1038d2f200e1b7494383031afe622c65990b51ae24ec4678897f163652a47e697c530365dc48278f7b2502305cb7c99949ef732cc7bd504f9eae622c41489851d322454737904f1e0a611c3bf836d21e63d3cc4b8e470a5e494c7e799b0aee325fcc458829268d4abe765898112fa4a1c4c58e9906864d9c4c2884906064abcc5e988b0d7225fcbb8893d31155dc6bb888a111564c6c888844f20113deea74972d2f7e5ad47bd58bdb11620a435c86d131794abe4be95b513053b2e0aa988b10521ae4b46898513163a644be8ecb255e196429b99ad0dba274c79390e90e764624b0690a7327966b6cd6897d02aa6224b468985255e14dc9339249240e64f44c2897d0cb2622c41486b9122a210c782984720be53f47e798bd0fbe5db2853d88b0d7226147829847214d66b6957815531165a3476588290d7226144c58e9912fa0d0ccd68f270dba260c39d9209036a0d4cb7c962722b24782957c15531165a3476588290d7242d46b893b119e22c1494c8bd51d1a4a6c4c2898b1d3225f44c08b8906864abca698f2731ea66b436e8207040a1cec69791892412260c5ce960d036a0d3c9fc83572df24a446bf96273332634460b91e12f524a9c84c810532825f14710951512fe2c6ca54928129d25efc8738f7ab35b58c474c4eb592fe3ad4cd653b1930a622c4c5897d27620f041e483cd307e26348f48931122e202c80d88532b321fe42cf9106a76326149d897ef2f865dcc4be57ef92fa261422a988b13163a6436e820704120814bf78f9121a6126cadb97972e1a38947e357c393163a644c0834331161d9cbe19202a7632634c4588430b264ec2b46c97d31165a344c255b5ab6a192caeb53ef9d3225f49f7966b2ded510e4c58e99108626142c9893312fa196448a94430a6e52d489c931b0d5e4dcc9cb588b930a622cbf6566b93163a641a19366a1cf25f4c1690e6b11725f4c4589850cb259ac8b7989919e23414c4f90eb1306529460b929917aa4a6cbc38b8729a658f4c7a97592e4656ecc5a898702aa468c4c58e9902ba056c8038beb216a35c41e08fe524f6502ca0391a52fa63c1c8c2937f1afe0c341c1967b1e45501e4c28983294a261cb3581552346305c5f59787170e2f547f2927b12fa25fc248988b0cb245bcc4c8cf11a0a627c87592992536534cb1e98f52eb25c8cadd98b513163a640ae815b200e14dc85a8d7107825f14a74882f1e0e501cbb292c12a5a46146bf96a930f63a2c7f192950706499cc2d566b92fa262c4c18985294a261c1e09889182e2c1494c8bd525365e1c5c394d331ea5d64b1e989f21d6622c29b90b51ae219646828e9912fe2c6ca54949723465dccb358cf12b7662d4c9891a50402231c8c2937f235635fc424830d2cf634bcc7f898b130a260ca52898707823a64c98820126fe2124c4588c72f0e627c128853712fa19641d2994b262a5bf4435844f115a4c6c9b0973f1d7a62b2c7fcbeb1fca49eca0597d31e0e3dec2c9891531fe0db48f593790d4a40ecbb68811246164c64c28983294a305c582929917aa4a6cbc38b8729a658f4c7a9759163625f44bf94a9292e468cb3595bb1a0a627c875988b2ee633c4c5a898b130e0f04c448537216a35c432c8e992f8a20bc7839765258246146bf92c53262260c4c58985294a261c74c83c13116627c1289787230a35fc4be988912fe20bcbb2977319e2305c582929917aa4a6c5c394d331ea5d6458d94a9292e468cb3597c51e0e58f4add8d0521d6) (ReplayFast.packedGroup 5 0x985284625f4c45849d26fe261ac45d88b12fa39bcacb8e4f1cde262c1df959729b9393e727898ca9bb622c4be882929b939be737937f13064614c45908d12fa55344c38fc31316260c74c8343247e4034c459483131540368068f269cdf39bc9bf8986a30b46144c34f2793163a641a1988b10521ae439d8f27109254dc89254838dba520c902940c9f874dfc7e189869cdf622c737898ca30b3a644be91852df14236846937f130d42367e18e99211a523c4c14fc3930225f47e185571302622c83c8e90a11b42344c68953311624c4c99508da6fe261aa11d42313053a46748908ca847508cbf6537f93164dfc1e0898d079a622c4c283c932ee25f480d877f1d1e46dc3dc915ea6ff4dfc4c68985122a622c782957f22fe58429bfd88b12fa2614aa6893d13164dfc4248e991d9608044bf882b092211c44c183592d1a64ec4c086590a6e231c75a92032dfa246c48f880f32363f0c7119023082654ecbca90c709ea15fcb41593b9d323b2c4c5898306b264eab46c98512fa25fc9bf884913165a3474c8fe5130214dc32c89831d96231cc45882b09223ad4c2d820106b2480cb7e91152ecd5bf64c2898b1d3225f4b7e992926e53f964c589831d960d64c9d8e98a6ff3a644c58ecb04024dfc4c14ecb9d963f94b4689851d32262c8bd929917aa3a3494d984923462facc458303173a3d749d2985d254e260c6bf893d109245044be865910521ae465990b51ae24ec4678897f331a12447f497652f8a606ccca8c1724f63dec4be988b105225fc2489765130a14dc32c8fef28853dee7bd8d2f040e5ecaccad88b12fa5be4cca4fef93160c3c74c82091fde081cc45882912fe1ae43bf8fc5055a59f28bdc98512fa3f9432c988b2a9a20a435c8e9912fe12444c19765230a45ec46a96c12f824cacb8a98af0bb652d27f2c9851d9626047f28cb323462c1494c8bd5253661245f58b8929a64e94c2e988b13160c0c7708fe930364ec467897c513064fe45ce8d7f10923a3495390b51ae25a3474c897d12fe2c6ca5492852e5a53a4b5a97bf25824b149cb82071a5e3decabd8e6f182e459c974539792fa622c414897f09225d944c1893d2282262c74c8343130a553435c93972cd64fbcb5297c12d825ba4c3286690bb614fccb9936510be5e127f2c98b13023a641a18f27160a4a645ea8e8d25362614765984923462fac5c494d3274a6174953988b12fa553449e88290d7232cc85a8d71276233c4b46897f16363f94a5484912d82260c5ce8fe92eca4cac9fc97c530364a14b188207041208146978f91230a567c6bf9799315e176c7bd891528724e72b18d6311d31)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800a000008040000000000000000010008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800a000008040000000000000000010008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800a000008040000000000000000010008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 100, 174, 183, 205, 207, 219, 229, 231, 234] 0x4a00800a000008040000000000000000010008000000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

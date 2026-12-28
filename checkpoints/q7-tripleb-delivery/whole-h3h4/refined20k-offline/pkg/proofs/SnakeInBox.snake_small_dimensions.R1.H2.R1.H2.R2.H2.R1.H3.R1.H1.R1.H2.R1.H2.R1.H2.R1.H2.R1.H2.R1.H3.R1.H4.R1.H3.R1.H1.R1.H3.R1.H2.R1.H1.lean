import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021e434839) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619431843) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1ac3184b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12222408809)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15623c45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f80e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1d439863) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x20220430841) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219431825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1be36c678cb)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x121892)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a625449883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e639471863)) (.fork (leaf 0x1ea1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120810)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2bc4f88f)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344678cd)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63dc79873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f460881)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c638a7)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758723e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7506a)) (.fork (leaf 0x1111a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbfd782ee)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xca18c22825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c5786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xced96242)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 52 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x19e3346584b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043e879) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbbd702de)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be3446788f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1131ed)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x110197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1be35c4f897)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c63867)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b42682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x15629451883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c578a7)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4b857)) (.fork (leaf 0xda1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19a32c6288d)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11d88a)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea19431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xcdd94242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10a16f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de344678cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de33c5788f)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21e434865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63746d89b)) (.fork (leaf 0xfa1b43282d) (leaf 0x107607262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748d1)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e460881)) (.fork (leaf 0x1662ac51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da3945686d)) (.fork (leaf 0x15a2444688b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3346584d)) (.fork (leaf 0x10aa13) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x114195) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21c434867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x1171a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc0d7a2f2)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3cc728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122814)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043c861) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6584f)) (.fork (leaf 0x10c163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x112a23)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda19416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11318d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446684d)) (.fork (leaf 0xce19431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1f636c5d89b)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c63897)) (.fork (leaf 0xde1b43584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc4581300)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234467851)) (.fork (leaf 0xda19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16228448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc78881)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e42c839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0x109151) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3182b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f88e)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b633c6584b)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11d80a)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1b432863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xcd593242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4581b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19a2344580d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120890)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c66891)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x12e25449883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e478881)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ce39471863)) (.fork (leaf 0xea1cc32835) (leaf 0x115623444))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3946686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758730c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f195) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f44087d)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x1161a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc05792f0)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2c45682d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x140850))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcf597242)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c437851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x1ca29451825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043c871) (leaf 0x128649276))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be33c658c7)) (.fork (leaf 0x101163) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1de39c678c7)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2ac4582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1181ed)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3446688d)) (.fork (leaf 0xce19431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec4f89b)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1b435863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c53867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x16629451883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1822c457891) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba35469855)) (.fork (leaf 0xd219c32829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x72064)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xbf57723a)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1d432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45688d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xce595242)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c43786d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba16c2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1c61cc35863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646b859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1121ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xca58d240)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3545a895)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d85b)) (.fork (leaf 0xda1942682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742d81d) (leaf 0x124898))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16625449883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021842f851) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3345688d)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x109145) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc157b2f4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2c45682d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x122894)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219431845) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17626c4581b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1942a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc678af)) (.fork (leaf 0x11518d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121812)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a23344684d)) (.fork (leaf 0xe61ac32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439855) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63857)) (.fork (leaf 0xde1b43582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x18620c21803)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4d82302)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4561234)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x16224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233c2904559922a243c55b455388160fcc1b4c36906d60d9a290c8d306e9147e16d83668a3b1ad44aa868e8a371c4c5a2870c88af10fc22b8aa71496144228ccafb0eb9145e2ba852e8a231f84284c9a512bd140e442888906d913f61b2836306cd13e62228951154d0a8e55288b1054622d227ac353069e0d9a234c41700d202ea1acc2dd08d10d5e1ac835706cd1376192832b06e5136e78c8f2887df0fbc6c244cd87de360a265c3ef1b01131e1f78d7e89830fbc6be43d387a6326a25ec3d3193112ee1e98c96896b0f4c64a44b387a6324a1efc3df191912c61ef8c8a895f0f7c64444ad87be321a255c3df19090f8e1f18c6e89430f8c636449b87c631aa24cc3e318d1125e1f18c66892b10cc60b448d88663052241c433182512062198c1088ff0f945fa441d883a2f9223ec41d17c5108e2118bd6887b108c5ea43e1978e10f41f08bb888f310f45da4477952a1a9a239ca950c5111be54a85d8854f2a4c15342a185421fa4553446d85ae1362234c40307e5118602080ba88bf0d7c1b3445d8a2211463598710889319e433d8ab6811b02341b3443986fe1894448861e885f365c3fd8d9887df35e40008d7a87cf2a8c17f804f060d01fe03f8a9e87c7318c1c08c6487bf320435b8c8287bb31c456f8c7287b3327464f813182621b3454e43d3991e0e9c648400b801630fc627400b88920f742198c190862302c2178bfb083a2fac1f783d907be0f8c1f383d300163c9c7928b7a8017002c5c443d387a62e5a1f3c3e717410f8e1f18bae87bf0f7c5df43d987b22f3a1f7c3ef17b90f76219843107ca10742118c2b185a307460b8c0718122ffc5fb8be517ae10e41f083dd176e2ee45d98ba7033a2e9221ccbc708722f0a224cc2f187910f621e8ba306fa2e9221ec3dd174d10e63328a9a886730341ca8c0e88630f942178bf887cb10c421983e507c20f745e48bcb17862edc5dc8bb3174e066c5d2443388462f62218c41d17cd10be217842307de2f6a217c41d17d1108e5e8800317a510765ef837f17c10fbe1ec83e517990f661ef83d917790f7e1f183df17590f8e1f383e3173d0f9e1f383ef1e4a3c8c5bc43ef80162e1a1f3c3d317290f961ec83e117750f661ef83d917550f7e1f183df17390f8e1f183e51e463c845bb43e580162e121f1c3d317250f861ec83dd17510f661ef83d917350f7e1ef83e11e423c7c5ba43e180162e0a1efc3d317210f761ec8b9907ba0f7c78e8f1b16e10f7e0058b7e87bb0f4c5c643d987b20f7478f8f1d16e50f760058b8087b32e3c1e9ca971715002e5498b7c80130024596800a879f0024595800a87970024594800a87930024593800a8753002458f800a800f002457f800a800b00145638006874f00145628006872b001456180068007001456080068003000455f80028703000455e800286ff000455d800286fb000455c800286eb2a6454a8ab286e72a5c5498ab086db2a5454c8aae86cf2a4c54b8aac86ab002c54880088683002c5478008867b002c54680088643002c5438008863b002c542800885f7002c541800885e7002c540800885a329f400542cf94f2002a166ca7700150b2e530800a859327dc00542c793e6002a162c94100150b0e49e800a8583203c00342bf901a001a157c80b000d0aa640480068547201c0034295900a001a145c803000d0a16400800685071ffc00342818ffa001a13fc7c5001509f63e1800a84f71b1400342798d7e001a13ac6bb000d09ce35c800684e31a34001426f8d12000a136c687000509ae323800684d3191400342598c86001a128c641000d08de31f8006844b18f400342238c76001a10cc61d0005085630d800284231864001420f8c2e000a106c6150005081e307800283df182c00141ed8c0e001a0f5c605000d0796301800683af180400341cf8bfe001a0e3c5fb000d07162fb80068383172400141bf8b8e000a0cfc5c3000506762de8002833716ec0014199800e16e40024197800e16dc0024193800e16d40024191800e16cc002418f800e16c4002418b800e16bc0024173800616b40004171800616ac00041698006169c000416580061694000415b8006168c000414b8b1e00220a4c58d0011051e28f8008826f1474004412d8a360022094c51700110476217800882370b3400241198596001208bc2c900090456163800482270b14002411185860012087c2c10009043615f8004820f0a1400040f585020002077c27f0001039613c800081c309d400440df84e6002206ec26f0011036e08e800481b3046c00240d78232001205bc117000902d608a80048167044c00240b182220012049c10f000902460868004811f0384000408d81be0002045c0dd0001022606d8000810f0364000408581ae0002041c09300090206048800480f3023c0024065811a0012031c08b0009017e044800480bb0214002405b8106001202cc0810009015e02f800080ab016c002405380b20012028c0570009013e02a8004809b014c002404b80a2001201fc04d000900ae0258004805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a843c58b4b0f1d053e0a78a9c85cf0b9c17683668f4f334438f8cd28f4b0d142c283928f2f110c1b3477f8012164a3bdc71708a11dde28d82750e360dd23bac05306e5135e26b8aa88e9b1d345e24483890631222d6c5ad1dd91dce2d68eea87b30f645f847078e0e30023b8c12b0266117a3b6caa300760154180465383fe07f455183730532194c1834353814606b41a9476b83be2b840f1476981ee036c0f046ff9bd60cb46f6435386fe0d4c37f47679c5e2354718411395460bfc08983008ecb357c1308d5c8ec734c46868d148ec3237c55b475f87e22b641fd430386062a8a3adc7b50f111d6632a87888eaf1e6c3c5475595460c1c56583028ea7102c04f84608cc30da429d45f38be62a6a2e5caa50b0a2a941a284030721170e1a283f6899f135c58684ce891b2a9c14e855f091111fe2bc81f0886728944438aa488632a7c0fd81f684c309843dd8a9a84c32a841308a9e87cb2a84120822887c7170c55543df825e08a21eeca9d01f609240a740fd86fa172a07dc0fb01fa2a721e9c891111a0db2054c3c3077e2ad2005c3dd0ea60f4c1ef841d18fe0f8c246847f00160f94218843318be31846178661183631440548bec8cc32fd46048755183a314c5ff866115351d5660b8c05182a30a461c8c3f189511fe23f8c25185e30da246cc2f091a30e4626800b18c11d4e09a8ca887bb32f465d875319560f746564753883a31ec25884bd094304d4653441d89421d4c2418c4d083a123461d475398ba120c61f8c48890710746178c3688470f84610441d87c211fc61343e189061d4c3aa841d08461d341f0475587b22fca3a9c70718051d3654d8bc10be62f0a3a5cd6b000e35b239bcda5000a369a399caa31b660b846da47299536397449c8e5e8e272a8c3948713154e3af44e68ebe8e532a7475e84fb1d7d1c4e75e84e91d7d16b62d68ee90aa23b9a2d6caa70b5a3ba42a68ee68b5b16b455546d39e120f3c78544959e220024789448d88fe30a424a87070862301a23fc48d0da60f6423f46d38e0e30121eccbed00ea2fba09acc9d026a32741ec8aa10da6327a09aca9d193e04d4554471183fe01b40ef41f183e22a7a10ecd21043a348a383cbfd00fe2ffa381cde51bee37e46f58ded1bbe2c4c6eb46ff80d6018237ec3750df30e541b946ed85720b9c14346db9556223c34546cd8d661c3a362c00105b21b12360c8770d811b1614882868d8726cc4ce46c190f60dd235fc6b700fe07c219cc339154507b6386827503da0dd235ecaa50d722d9445b46bb954e25845ab8962846f2a6c11b826b0cd11ae64578aa484eb1c2413a870c84130cec1998372840b2a7c0fb81f100f60dcc1048205156918de54f86370d5f01ec1b946a79c5e38c41e388e715491a965558a1f16ca289a22fc35b08bd07e60fc8a9e88db2aa4282846c8a9b153434ec551154d14d629a8aaa8d371ed43334111876204441db413182621b4c550468d84e609e43854551947a15445554653954607ec0fe820106e60cbc3298ab48d13068c0d2836682372a8c18383e7154e1244244811b0d111a2e51c894514511a2605b8372821f043c1b9468789be13ac55a4685955213bc09584d08d072b4c0f0467b953a049c54e80f302ee055233cc1fd01e6078a332c03d1539198e2ab820103bd194e55184df06620c1a324c1a500c1129e0fe81a301ce078a252c4a5094e0dca323c09701360d9a322c45508a60d9a321c4e109da2ad2320ca9b0cd60894333463f89ba0c0231ec8b1154918ee4ae8aa68c7307f40fb463783e207d4058862b83fe0dca314c0730175187675089a91d45186e47188e906e9186647188df11d20dd43938ab68c2f077456781e089d313a455446159552135c58884d08b5715d42d544f989f21342309c09306e5166645285988c233bbc2bd8ef08b5b3b9c77485ad14822a92301c5050c05183e3888b310e1d18362d18a1e8b8f24c42e3460b99ae33b2304cd210406348a303c6c70b191816497890c8c070af4191460195421b243c945ff91722a92114c229154117f64cb8b5b133517ee36785f98d2e1a3a2e3c7bd0b8d17de55484cf1642134a22ec50f08b917d62678aa887933b441e48ed28bc72bdc11443c79c5e0f1c71845df9d423a8c4d989b506e9176e5118b51145117667048e1a8baf39a41d48e6a8b9f3bcc2e745d5925e0d741f845d3887e14c22e8c7ef06e90f2e1e58efc8b9f0f2c77d45af8b5e2a922e4c9a313422ada2cbc6c70d6a165a2e3ca6b14fd17165298a4d156d170e29c8af50a5d16fe2df866c8b83228c2d445bf966219ba2deca6d14a61ee453f45bb932a2dbc4cc45b98d3e0dd22dbc54f0b6b069c29a45b38e761a3a2d8c54f0a6916be1c68b05071d12a675084a91d4516b677385611dd116ae0d3853a87973bdc1e58ef88b531d243a3836c8b4722842d145a78f1a2d443c945a596360fca2d1c89f06d916863848b470e15167e54e86fb168e1be22cec2c106e908ae1158aa0844f089c550459b8f6a1e322ccc8a306d903f607e86a5154d08c61188aa08a6714cc555451f85c6147a2cbc3810e861a54347459595561d0c2c8ca3f1441163e550823d035e08b22c6c6b50e1116161e283c106e5160e363851c8b03218c5ad88668aff2aac5138b69144515f6039823d017d15b64a9895506d9159652b8aaa8a43) (ReplayFast.packedGroup 6 0x204627282d709a9131e73c8e55098d1f067198e428f13384471247659c2238823abcdef1c051d366e38dda8e97371c6f047338e961cca39bcd271a791c4e6938d428c5f18bc688470799f6344237eccfb1a2d12ce2598cec826b04d466446d399623322356c135198513066588cc2895b11f43b28df088fb10bc39b8ddc885f10bc23e84ad0982363a217c42f1b9111f6354847d102e3552354c65f102a34fa32fc65f102634a232fc62f1022344a317c62f0e9a33f2317c4b30e2633ba259c4ab09663362255c1350956331224bc09f0dae197c3ad8a9a826b125c09a8cb2827f04ec5508127027e1d5c54e406186fe025c03481b700c10cce19d887911020ccc37e45fb95421b5c3da864f0f1116ce36a894907021ad434c85b28bbb0e044a787470bf516b63e086ac8b1324ec317458793de177221ec9ef13b110b652e86a8868710b41a142678b12099a155c58705550f861f08c45087a1c1c62c449787c2125c3698c4687930f242d647298e5216b2424ce9d1d5d211e74f8eac908b3a7475648439cfe3a42420ce7f1d1d20fe72684cc907b38b471f483b9c5638fa41cce2d1c7920de7158e3c906b382470e48339c16386a418cde71bf520be6f48dfa905b37a46fe482b8976374a1f7cd4907dd20a66a583ee904f347469948259a3e34d240eccf51a0d002e0058ce49037002c67143e190360f84611481b983e30d224acf01092912f677f849489633c0478244a19dfe3c1220ec41d199911e620e8cca801710740058cce884711e465a441d9036128425e84b10846107463e481b88f232e240cc479196d1256781849487973bd41e545ad9dc616b23b9cedf0ee50f2675d83c88e533ae41e446199d6a1862266ce5b0999132e72c84ca8baf395c2eb87291cc5175e2eb8e6e8ecb376439bc42f1b8912ee6ca84ba896b364c25a44af9b2212ba399cd8d095910be26087330e6e362c2178d9a8e6f1cdc6d447338e6636da1f7cd5b07dd12666ac84988903355c240474b9aa611f2260c81709821d2c6a887651ac11d2e3a58d6e902f34ec40acd251027343c408ccf90e9b33ac389ccd509673304255c135195d125e62b843c826b1c1c09a84b3095631d462a8496826b04d4650470798861b4e60f8c3087b32ecc1ec44db97620f6224ac4db092a1b4c7874495892a3c5a26dc4db0e0e1b4c7864707892a3c521e4c3c91d9e1c4c76243c987923b6230cc6191d9a1c4c761461987923b5a266c4cd0e52399a266c5d71ce5132e26587291cc9132e2eb8e70898f131c3948e60898f175c73644bb8976131c2178da2898f1cdc6d844bb8e6636fa25ac4b5097610bc6d044bb8e6e36ba25ac7331b7912be25784b5085e367a25ac7371b5912be3998dba895b12b4257842f1b3912be39b8daa895b1ccc6dc43ef87de12b43b28d68895b1d2c6bb4499899a12643b28d6689331d2c6ba4481899612043b28d6489031d2c6b9447d898e11f43b28d6288fb1d2c6b8447988f212ec2118c79095d11e609a8ca4887b10f425a84ad093231da21ec13519450f66240870707b211f421e84790e991116222894b154d136676389e71d910c1e729840d1ca10a1e49c8a9a821f0004551830707ce043c14344d391ce1862219c54b0ac6157c219408d955229c455084d309b2050c04640e3870204e408280e28ec338bc71886a70ec11b0e3f786c28f9f000440f87f50f9d188e550812f07c9187e1bf86230c3d1b3638b86cc901f0dfc03380608eb32a843da87588ddb0004376480d954229c43ac468383fa03cc34186788bf30e042fc47c986fe01f4030464986fe1922345c68b155518e654f81010c711756000829108760a1a2e3c37f00d20d2c03040098012171a2dec9390ba9162e00485bc84cb09841324583955628ec4a68a208a3b0e0428e44cf8702160a21cc4cf15510f3e32d873d087108b6550822915d208b20a9c409079e13ac2c54151953a054456d81528f7b1ef400489eb126e29fa2cbc9550b2d169e2d38aa0812b0e5404a45378a6e2aaa297c52f155514e629c8aaa800f001c3e4438987122a92405c0010f9d20264af8aa6900f00144084805879e162a3c7c78f15411e2e3c58aa0900722cc552480180020a1a3ffc8b515490ea61d489428913122455347fd8702038a1c3c38715490e2e1c58aa4871b0e34552439187222a9221ac3a908690e3e1c78aa48fe70dfc03042ff85fe2a8a016c37d00590bf617e8aa2892312445534487890e2a9a245c48b154d123e2478aa6823f0e9c08f415782ae2a723f4c151153905360a68a9c8fcf054c54e415582aa2a72268c4d11551135626a8aa88fcb134c554468f87021a3a0f9c1f3153d07d60fa8a9e84ef001c13b41f783ee2a7a3f1c30715450c161828aa286030c0455147df89b22aa23eec961154d1f5e4b18aa68e031c0454e46fb8df62a723eac965154d1f461e78a7a8f9b288c55547cb944e2aaa3e3c00914fd1f1650f8aaa8f231e4455047c392b62a9a3dfca2915551eee5128aaa8f5b288455545318a622aaa3d5c22d154108be1178aa08cdb19b454d479386fe187a338c6711535199e3338a9a8cdf19bc54d46698cd22a6a3c6c793154119ae3358a9a8b271e34550449b8f122a82241c0090b2501060208aa28847126c2418c5b185e30fc6228c330846028660d80a11839120e61f84828f53))) (q (ReplayFast.packedGroup 6 0x26bc2568e028d5b0f6451186ac8d53288c1ec86a8955b0f64511865f1a7912ce51183d9096512ae51183d909550f8651183d907c12076005881c8e53136439443c989b20f2230cc4d90c31210e51288429083289442044cb860e132a266c3071c9e133254cca251cf52a5e5128e7c821304243fe404d829e01340aa4a95954a0a74201834507111d6e3ad8aa0952304c454e812f15512a3e0a0814306cd2a363048d2e95170dd445f87ef13312a2654e8241025e053a543c895112e0db24fcca3913f12a1608a837290e72a7401e824910e52a0e6f583331bd92a06554850f027a17d253fc40b006602ea53ecaa30066239253dc5f113ca217a53ccd210436348a53bcaa3065600e418242df85b20b7c1b34a75954a01cc2af83868b87101c2e1422d954208f411645b5955615d42da45fd917e25142fe4a7381f61a8c0f14a6b928a22fc3eb4a65954204ec12e822e93773a844dd8ea294c70f6451184ab0f4e182a530c4d1164a1f9252fc32706522ad252ec07300ea18f2060c0bd159e03022f0c5e10b9a03f2527c06d03fe078a521c0f91485291e01e84170c5109462af8250948700f427b8158846309741184a419542164c3c8864f0b51287e1e587730b9e287a51ec5fd0ff217244f08992946f027c11e822c94630b74514c40b0b4b16941fa4a19954e28e440dc7d90c75002e511881b145232fc5138a19001528a623c800a944f27c46554a25955239d42228e76944731c407d8c72935f26bc5514307860e2a8a50fcf0709292866211841c942f1e9c65649bd953a00c427380f9029d085604f8990808b08541078666805f0114017802c937726f44dd83749427105420d8ab4941b10841fe428b8516266a505c40707f92826326865106d90676018802c833706740cd86668cdb19b40e28666808700bc021802c89d313a45534a0380fa018233ac7170d661c2a145c28b132514f62b3853d0a7519ce33a8673156d273e11189ce93ff2aa409784e709a127f617489fb884e1d7a06cc0d906e527e64a287cc935b2a8412e89ac93ef0b7455149f58e2e0dd24f5c7190e191f4e3e9880a84a301cc4f5422384a2088c33449f39c4638d21f0cc2f07c1136e066827687b3136c02083d88e63372c6ef40bf99a21cc4669404b817e012c05d45af954a01bc1e285ae93e333440bf8cd293df38bc1eb8e3093db3a1c74b49eb81f2076a4f4c54b0a75186e717861b1c61096607c848e836f17fc12c863c836b06d40db8366835b06ac0d6836693bf33443928cd28d231a4434749d9850e218c4e8c5f11535273e11b87fe93971a8c54e49c998a631444e2c0cb01a20dca4e1c3750a421fb446549bf9c4e38e24d8c1910316071c0f6425795520ba412b49af9b0e0a7c6c449ad8276089a4cfc0490249264620383f28df71bec0e78700931b047c1b949899d16261674c8ea892ff1ca430c83cb0ee612842e784bc8d8f1b1c365836c92f333fc68a48af915e2aa245dc627117525de04f840707ed25963388b390cd5258e55484e70c2925862a7853084af095c554469d8c6a1e4a12bc13b0a1e17d211ccaa10472095c3d545638ac61a724afc87f10fa2ada4aecaa709de2a7435189cd0fad256e3cd860092b314bc2ba8a9e92af026404e83668543279c3f2429f85420a7c552495593ce143c42f47db8fb61f3a4a8caa309de00f417f494b83e62b8c0fa494386da247407e4941837a06ec428493f82ee0cca3cac79b0d921e5249ec9e70fc922ce2a488b285372a9414d83c1072124ee0a0814308bd24e6222891a81ab2aac2ba83e281a703540698ab492631b64097849a925b2aac2ba85b68a9b28e4555854d034e14d2492c49b16921e3a490ca9d09de03e44908133029d248654e84ef01f20a4448c814e923f2a7c0fe810103ed247636b86d506d9246e36c84d0923304ac1b3491780fe199a489caa7156e17244e087dc9223277c38e870c92171ec43dc85c891ff190433581eb117d08ce12e823291fb1bd437886ba91df217c431828303d923b636886cf06d923ae28d871d0e321712473c0310c5121de04c88768c930d7c04c864891cb0c04581830491c32a7c0ff807b03e5237636785f891b71f5c154863a91a3139445748b1928e22c22a8c5510a921eea467c5750af61f12466c181030a1612464c23d013e068411948c786ce1a2407148bf934a269c1ba461f8c62187a45ec445086e112c55388b994761eb245bca9d02f600ec0a841f7953e07dc56a81f8916b153c459c5510f59216616e809d10b122c63ec87ce915f134457587de8f2f11043cb4629849218a2456c25b04c62ad2455c7b10f32169a454c28f10010496018809d024a00b2453c2bb100111a63cf809908d116de2db8aaa91172aac2ba852f10f706f40dd836690ef092403380ba90eb0a4c4004255848209543c74873953a13dc07c814d15ca053a438c17702f60dca437c073071121b6551829d09ee0bfa324c07d0ac3019c32445518aa21584553420b953e040410581f290cf2a7412480eb029d216e4a284f909ca2a9a42cc033027a00b2429c64b0f25214617782f106cd213e4a6894f06d91066551891708322a92426c917154613bc01e830085430a84551484b9c7238ec1e38e231c1a384a40bcaa10d921e6c3c8481595421b5c32e849a88db1394554843708d9204e0618ad10179) (q (ReplayFast.packedGroup 6 0x2bbc663441d883a337a577ccd119a62bbc65f4bb99c020d846ff499186a226425dbc7c3176b2dac31d4bb38cee19f41ba41098346113c0844bb180e609240ed8baf95e20762159c2b310012eb655184e505220bfa0bec64b0c9e0db20bcc17d02f22ad2041c90905c20fca02fc3730c5601c402ec05f0106017404a4bab9546100c14e83e697330d142138b98975332b43698a9d19b633744f88cbf09812e9e4c78e92974b2a8404f82410455178e13089d10e1908ae55085e304551ffe3ff840d881a2a8a5ccc2d5173108ce0d0823297472d945d0ce351c6e1d9c70f8764973f2a7438b869f0e012e760f0806301ae1372204c40915692e6e550823d013e08a25ccc40307f52b4e04f8a30830f078456981e28307060c0c38584972f2a941c78ad307212de64f385f6904b20946868d18859718ec16587dc968327943034a978022005c22f82b9127f109c1d84231954204ec11841c783d6071c337490b954a02a455a85570715210e3518a9d01f61a8449f87e690832a6c48588fe860f0c1c42144cd899a210a257c4cd1081120624084ae88f311e466f49af883a3382421ca971085132e54b8e8c8977132c7198e46896b12d44d784bb1ba92a6625a8dd08baf12d46e744cb8bae2a62052ce4b0995028e05180a48e4f0f1c552861b0e561c9c3b046598cb22a6a32bc65715352c3e0c78b7885cf0b9c1b38797168129ae5358aa6958708f404f813b0465193644186250c9921be552855f10dd2a4e2b18b0e811302245614a438492290a4fcc42705aa0fe24ecc9f91555257621389d88fb7251c3ed495b89ca25724acc95b15411d0639f8aab0e822562429c73d0c4a214a455c8ab154128865558a39128a2882408c8111551234655482dd11a114462888aa6924b101c2be48e585b61134558489d913a1932367c8790412220440c434788820d1c14986ec844f089c550443b88760d6c15d86c48d2b249455046318e761a54367868e8c431cf4318862110a522c64728aa2911b2234458446d88da2aa2239c07508e50a9e14f82a6854b0a7c54982a48da71ccc3694b9594ae1efa5c9ca3f0f752e460968ab4971f11342278366971b1cfc3d644ff89fe142c11a4b8b955619142984b8994722aaa5c3c0f915392e16555888714ae27e25c1c4e509a12e0672484ca96ff17c43844b7996f22a9a11ac23f046a2ad25bec5ef11dd0296052836696f7221c5554b79917e1a844044b77860e21025bac4ab0966182c4f88cbe96e713bc52f830280bb016402e81de96e338d45b2ca991c8a175a4dbc9b71d45252e4a58a9e8107019404181de80bf017c03c81de93eb1c6c4fa427b84f60dd25aac07f16a92d7e010801f13910ce66f583391bd92c4e3ec880a8f8337ac5898dec898f1f042634b1d8b2609840fa4537955614c458e853690c724bc2f88862959b2a6c497866682af2a740ab8acd02a90b861708aa2823304641b9406383b6018c0f04b5b9a2a34aa4c4ca9713112d6601b817b02b118ae0fe862a96af00f412480b896ab02540ff8a9e96a70d442a7853a969f1acc4f2870b16961c3a473c407013a239a5a4caa70d3e18ea44cc899113a0db2016c143001a0b8c019802c968f00cc17f465b954229c41b685a90cb6126a113c22f15ae089a5a2c8bf133516fe2df8a9a96830ae41a38874967f295c3454b39889a229a59bc28f061100b61b3864700592cd60758158965f093c11e859b8b362a82580ca9d04821fa2181caa306062c041804abf8ada2afa596caa309ca18fa329c653165713945514b29809e014c05c4b2582262c92593c7cf06d92c963b683729647392474c84cb163f2a5c7454b1b953a04ac57e4b1996020e3232ec65d0cb60db2585caa10cba2c2a58bc0fb0f852c5638f851a9623279c2828a5713392c1e1db8b0707690a7e14f8aa295a32a941c88ad107152c3e552841700e60e32585c16902b62c2c5504b05960a2a9a329c6531545265e4ce8b45132d2c365538a39128a2c1257eca9d09de2bf2329c8e50072194a585c79b11da1e2a582c80916821f5257fc00307a20dca57ec03d029d18fe55182d70c7d2bee07381fd0c2d2bde3648a9c95eb2a8c553829d02352bce3fb880a95d728ec5154ae9819a091405c4ae581d62b7e12481da95bb2a8c20b8950959f2a8c01c841715712b2e550873f0f361ea2563c24f03b51e8e3d1803901712b16364859a958702140718a9e9583251455fca5714552af607d87e68f3f1e6c3cf87e88d3b375c6fa8dc30e991936326869c93d702ec02f80bc8f671ecc4f54abb955606e428b4195868a027c2138a0a831b3344669818d032a0dca55ccaa3053a139417f40b3829e02cc3f440b583b602d40ef4ab38be219aa558c347057622a23cac7b50f29171e03e85c6955f27343f282d71545174e55585490ba5123655384e5091929d661f83e0944b13d44c8497f95460bf45868304870f2a944bf838694472a940398a750abe25fe58a8388907f153c1c4459b8caa166a40cc3a706e9136626c897e860f0c1c41f44c7944a0c1c26345d7860e175a399ca23103110be4d7873287b3288c4d783d9085e3782257c9af095d197e51183d90cbe350a25ac9af096920ae4d7882a88f3288c23c44239446108a09ac3d9144604d220eca23083911f651189af07b211f2317ca2307b218ba256c3d91446) (ReplayFast.packedGroup 6 0xb844f287ef0be221921a5c79709a108662f88c0a840f014410c820706960b041408219040e200c54f87490b6e2aaa1a5caa105020b04401834512ee27446054309920223cc2ff426d963e3a6211ac81f10420db2028c05117f62aaa10fc417168d02363a78c1280d72a9c4d287d480bf04cc48c40518ea201441608a9f03520a040cb800503322a8c02f8aa70a122b544d280fb04da11dc54e87d50d5613ec2c48aa900d6087c538808d1541087e3df8a9d0a9e2ec2046c12f0476013403bc68303c501ae5b1820708e5017e551805f09ca2aa202fcaa300a20afc1608281032e06441848a7115422aa4046875105022a7c0d482c1061229c4550805f03fa01dc603855f03ba01ac316408d982a27943f787cf0d860a2c4cb826f117e0db41bf820716c60a742af8487092203c4220851f1212100c1a2895d01460ff203bcb6300ea08f43b5405f86122aa45388aa10ea201441608a9f03520a04002805f0abe2b842ff8419047a293c21e405f86122aa45388aa10ea201441608a9f03520a04002858715462aa416b8a71154206a4002807708de017c1b98071046a104c5548a7115420d1c2b584ff0bee023410f834b0f9108d6551829d05ae1f8c19383290aee15ac11a407795462aa416b81a9000a11bc02f83730e2201c455481a913ce2de43ef8143043e1e5c03b834b0fe51c4614586b711c1161e2ff8419047a161a316c30915462aa416b8a7115420d1c60b800f17b5167e39b842e8b0f1c4421e446f95460b5c5d5430986121fbc4cb443d95460dcc01c8b2c861301443df8aa3032e064445f89b3087a0c2421f8aa8887b2aa402887bf153e065c160828116c6081c3a884730aea18b42c3843d154a17fc48a841900ea26cc0c888bf0a962a8c0d4843f181e123c07885ab06ca147c0cb8191117e152c4d9848f01e203ec4d589e909a213f4012837d08de2a8c01989d509a2167c013824f01751d4602882c1153e06a4140819703221cfc55087510e8600043f5880b132e2a8c4118aa9117e26cc55384e514061d443a187eb00a20a040cb8191132e22fc553880b1046000439f8aa105822a7c47888110bfd280e3df843f09a2050c0a0830916c601d41284309954e0a74184481195462aa42728417157200cc40847518e7e0afc54f8c1514061d44554837d15420d1c55182d709ca2042501c2810e9e14223a8c2c105021d445b14811982e018603e834b00c10c262a4849084a30d9c32384fd0f91014615f8a9f05020d8444788a3154a2a8c55480510e7e1d0c5508c1506122a742778bd3007a03ec12885088b5f0a743f14309857e228c0288743153e06a41b0888f15462aa439f8aa106fa30541408ad5154a0d1c272829d05ae001420b8a030b5e1e5c1b38a8f1022279c14586b70ffa03a41b984dd00720c2260bc797151e134260ac9e50fde2084204c5ef10c9078e315837300e2078a028caa3111e2a941b08a9f03520a0420b807308122a9c2848ad5134a03ec54e87d504923034341803d09f62f9c0a6805101712b5655389a516092a261dc8ad50775094654e81a90482280c544825101da1d0c1be82e6857f0a0c15f89968a1314245534c1399ee182467f8b5a982303e46064c0f887e152c12c42c1850a0b044cb4c0d8492293a605c287084e27943f78997057e2182604c4170811301e0cb819101f603dc40488bf154d301607d8808980713c43f24c01955210fc4684bff81e2038a53ac0a114e90aa66808d150f850a0614082a9132d2ff62eb8de28ba7152421f85d315f214e212ccaa709ce09623dbc7b713c61f1a5fdca9f032e06443f78997117e2a9c554857503522fe22dbc575069216da5fcc43f06ba27a25fbc73b0e7a0db25b1caa50d722d8c4014bdb8146109c5ed4bf59552139421f87de96bb13bc3f24233827608ca4cdc07500e6200a4ccc99916ba266a5f9c0fb01f218ea5f8c139027a0da2204caa5053a288a1ffc3ff081120661e888e31031204e029881297df2a8439f87a897db37ac1048dec97d712046958d4094bb37ac3678dec81870304061841914b908be0d0822e80cb0e240328390890326bc240442f935e10ba24cc9af093120a64d7882887df26bc1f7447d935e11f2256c9af09592fa61a283b1076a10a40544be7954a0dcc2c28297071d2f962b187be903320641b94b2b96562aa2158c2b110012f8e20b8aa497c324bc4774bdf8a8a2012449c7fb057229ea409c03710250d361a6889315492f7655086d50eb12f6e201834507f92f665558a3f110e1f325ebc2e91313143c2fb48339b963794381882d1c0e20cc70b88371c4e2ddc71c88451702262426c45919556223c2c84bd5955629c444d87c497a72a7401e8a8897a31d9c70f4bcf8abe076a5e6c5631476076a222c44515512f2e27884e50d752b5e55484ef025e13424d6caa114ca2b5c4d64b7d90422df239cccd10e72334a5e4c5f10f6a09d25b5cdeb110237b23e1c6091a551d1655486c90e8a246a380c4f109ca1f0a13dc6fb04f61c022a3c5471009265641085ef10bd13c62788aa29327264c5b58994978f1e643d08ab6978b17a438d870c90af215c0f64bc394e21cfc3ca4bc1816e12425dfc6350ccd1d162778a9c8bf3253c2fc4201840207ec55a47438e861d141b64bbd84c21eaa5ddc1f703fa18da4d7cd4f049e353220ec9af083a)))) (q (q (ReplayFast.packedGroup 6 0x317454f47a5880e1e92128c1b504a1303e60b8aa897772eec54f4985930a2aaa2c9c5931541202e4a3880a843f087c55145d38ba62aaa2dbc5b71555121e0d38486978719545e14bd797ae2aa2587c193161d178e12e85e2958706845614459888a1162564cc0f154d0226045808888ef03ec23b462f95922a7a154c2a9153d10be317842e98bb343414582a9185b35146a084991859316e2f2866a86170c2c189875e94b7314c6288c5b139126664d386b11331276e2a585308b5b16b44ed4121953a048443346bf9332267452d86be923324642174c5780e202523b9c7730e6d1c4e695871295933434154432f865e18aa39bc521117e2b241ba465f81f6076a240c65f090108be550823b045d13667498aa71d02187426c460b8c161bf2317c62f0c121cda620c5eb0e112b263f887e1100d1f9e0aa8ac90fcd2ea65d488b291df37d447748f585aa27ea338c5e50ce11cae6298c5118822722340c9cf11ea1902269c72b09a519fe6298c510cfe1a042e246f998ae10ba25bcea11d46177c25c84b70df1316e0028bb290d31fbc43449a5934a1fbc4ce416382c607c23e1c7c3153d31662658e98979f109c16a8bce98af309439b4b6b9bd637b45b5877298ab1fd453d469d91de1f0434e43e59542027c1f243d58cae027c24d43cd9c5e38c41e683d515691b0e54e803d0d850796555857103c910c654f825b0861313e6a28498989b23d44e7481987ae2062625ccdb1165312647084dc914f0b7c4534c478a8214ea622cdf311dd310e01e8b0094530b545144c41874e2eca61ec9a313422a6c3da85f10cd6190461dc449117d0c6e18c831b0ea930e6100894a986f2ca41b9432f865e080261ac4c10c151e9603987a4986706c40d9836698630d744fd4c2d8bae120420441dd83ba2b6c0ef4c2b8c163402614c07f129504464a581110c55309e3da8b7e984b182c3834c23868a16141dd4c219c5e38c44f788188eaf1d3452e8756983f37346ef481991d2206260ec7070b3d306e71181e99be623bc709413783ce07a41d84129825204dc0aa4c1999a2334c0c68395143d305601a814e8d5f388c5b843bb87760edc15a86ae90973504240483d8c16340468a41579c4e20f44258b771702211458f8e991d5218640ab4801857220024c2c5670a8214d22a3c24b0a8d1aa6354842e89b3211458f898509b1302e25b84b906e5301e75089a91d452fee2f4870c97b705f41b68bd38bda03f2376c6ed06cd2f3e1ae840b013e0ff25e6c24d083e151a5a6c36d10a718d442945938f6a1d6c5a685929773292c31d4bab8dfe3702207c40f10092e4e3a6875690d321e44344b8d9546102c17f49678fc2259a5bccaab147e2e325bacaab06a2174a5a7c91f0c6d2d1e0d08a9e968317c45a04b3381e21ff23f5cdeb12be37b23e9c7eb0fa52cb63bd83750bca1dda528c7ef0a2f21e4430451586ba145a1a1ca51156d0cfe28a8343067d24d665f86ad12692bfe1ae80d495f324dc49385c8942f27bc1b983d19c5e0f4471849358c16285c05047c7926a1f1a55cce2f1c6227bc57f861a8d432a9c0c781930d4229aa556caa70fc201aa405c7d90fea202a392c725169d2a362bd85750d15298e2f28374943f1c943968374940703ac08442179a42085c69149d581d61ff20f2c35d07c507160e281e50e192586555835112c126be1ca83748207040c08f49ab868a0d621f8c45f07e121a64328b3310d11dce43c83748ddb13f437645cf8ee6173a4bbc50b14bd20ce2b18a39091113fe1ae89fc88132ee427f8832814310240508b7492bb10240508a6289b313fc26c475797721d5a1ecc409014226bc1ec465f8142102432f4835977220d22eccbb90bb104d605081348c5f0284204862e8d5b028435646a98142102435449198142102455644b38142102425944ab814212aa1f0c0a107c1182e204860a903b102440e400b8812002c67a8d08879713fc1e545cf89fe173a477cbb91c0923362048cf29167102467845399772381a1ffc3ff156a10841fd44ad955614e457c853081db03b43fe40ff81fe1ff223ecaa3081625420f0c4091772028423e87570a1212b20abc4ff0792287a06bca9d01e6055c06b81e09047158c3b1838690232fdc4ac47f38ec62f323cac02b06451d8e51c807315491d462f8864111dd084e1098ab48e9f2fdc3ca47138e261202388caab14762e32361c4f7029d1aae0788bce869b0d34447838e82332a6c4978ab28103020402981188d071374458462d8856120a308c64117c10bf655184f705f91626555888f1725161e07c8bce8ad715e454f45098f82375a27fc611153d104e68d8762830723340c180a884371524555856311662dbc3dd42178436085c1b9440999ce06a467442c1955213bc457428b953e343468c8a8c835306a454f4281813e102c1f9403b80760c02103caa108e6164a028c05117f62aaa028c413154a081c204805105020b844f287ef051609bc27f836c80a3014410c82c106c21d7a27fca871015102615f805115521024160821906c21d7a0fbc6b703ed1046315876a8583014414082c1082617fc208821909fd102617082e913ca102227fc3fb07ea0d7404f87bf16a22a82204c7ef081112463da8a408433086454d44878aea2fe2239c7b5153511be01d863e88272a6c028821915520d1415f875f13fa) (q (ReplayFast.packedGroup 6 0x222c54f420789e21f7a0b7c35d13f905b655388bf0fae2ab42dc404785d2011c54d408d95561cfc5388590808f011c0468443153e03bc6678aa2811b011c222829f02da2aac5538a39160a05bc54f8ac313462684046888f0db6327c52987470e92195444787cf046a23b430288ab0ab1023654f86091a1a05b40b780470416044467b8aab154e2a340778aa3199e30fc1f08733083a340c68c8d2f103a209c5618d37189e12d451c8c9f0352022c21880870dfe111414f8b050d1625d47498e41167e387c4d089a91346269c30e864905f23b6c28789fb155e28a45cc863b0cae38340468a9f0c1234341f08733083a340c68c8d2f103a209c62784b514a606a474087a10de630bc33f81611956257465c82a90e0e212c2cf8a991b9a20bc38185d9119a20dc7138b771c722e0475884d8811b081c36e8eb10fca32ac2758cb91b86175c04682630c59082e0b68ca1155505be54f804701de05bc5eb864905f105be0b68aab16a22a9c5c28e1f053e2c344d089a91346269c30e8a391d023ac45388e4114da299c54f86091a1a011c07784451db6143c5618649194227ec69b82f913b20dc4557857b12ea19fc706863b1d2603ec3518cf7103a209c0b78b5d194a333c65586890116370c61f842302c212c41f0841d185905be6868a9f0c122a9c3518cf7103a209c07d8e9306e2383469b8e8115563ac45388e4114da299c0778edb1b820a9425882ab08b6116404581a3187e0f84399841d1a0634646978c4f0bae0584204884b1826330c617813482c32a7c7178ab90c361d841cb81fd0416047c22487990f621cd4003413794422a340d4894a82232aac39f80e5947e327a02ec66b0c8230ea024c62b00ba0dca023ca9b1546234454f8aa7053e05b45558b0d135225146668b3f14722a8c12b81a9084e143c3248ca502222a340728047009203ec31d84f109aa04e40b7845f195d0126071804881cb2a7c0b68aab154e2a8c6528649128a28e4213850f01ca1f7a088c16d19422aaa072c29f0a1e13c417b863b064603ec07288c68093109c023804908be0d9c657811107760394571813702c201ec4c642578a1e32d454f82571676192455182910bf12cee0d18bfe8cd319bc59d866899ab0d9c3448bfe999f19242fccca506cd095e0b68ccd15560a7c5538b0d147228844a287cb12e617e454382570bf533360b68aab0a1e29c454085f50272117c4fd4ccb83fa07fc21e4cc98bc20dd2662c0c9019f033c1b94bb596ca306c71a4ac7975e2b1a59fcaab110e2cfa380cbb50e0132a61b984dd008e0c8a5a6c95708160ff2281c50316990be609e8ca885eb0bd417c80c0998732e45138c4a936f3ac430c4369936e3a820d9c1b3101d0176036805c82db2a8c0b6845501de255c174840b194a0da421383fc977317841b6416d82da0d7406a8a9e822b0454315408d9d022a9c27884df079a10244258c13011a2ee2616ccb91a060a2c6098c2c8a67069c2ba853285971e641658912987726844d18c3a96bb049c5ae4cc18f1e08345664cbd849e02ea65dc79b17ee1e2a5adccff16b6212a5e6c4eb179932e636987a718950eee01183ba996f2a9c07b861701b6123a653c1fd194d1a463588690996b04c42fa4cb38a1e2a0465485f499631ba4370863a995f18e431b83bb822a0eea654c13906cd05b61748aa3081605b4077852b08aa255c21383fc82db2a8c65282e90a1e17d43ef813905ee2a7c0d38575084e19241b380e505120c8c023816d02de2eea653c0f70c2d32960248858830b109c1fe4181830206141b94ca38e7e1e6c64e4ca1911e0d844fd4c9f8f762dbc3d64c9d8f162cec3c844999a56126264dc0f306e5229e4538366991f29d46474c9982d61e7a05ec03d081602f264bc8bf1011325663b8a3108a611544ab4589955629c42c44c9380822f4a648cdf70a71323e3698c4a9887310c54e4c8d953a092457e42e585ca2002645c18b0c3527e620589f882af14e40ab4c87990e2aa20abcc4502ad0d2e51882dd013202741a54c8985de110426849d193a22b32216c42d08ed321e16e8ad6892b0b743a2440f8ab6103a1e5c3cb092932162ba84fd0a7510062008a0c990706a439f852e8e171cb43854c818ff224cc53d44819a1a120263fc5f10c8131f63da86d5123a05f45df4c7b80be1342302c6550c0931e671a80a498ef0b74160422f95420974117461195361ed4497861098831ed46204c75954204bc5d24c739532378a638c03702a12f7e1298bde8ddb191437648bb91a622ea637caa1025e20a2501c12b140531b62a783490b5531ae54e847d15512bce05983728d271f64579447d95460b7423e468f8d261a3a25ec563147214c2250c4a1097931a60e283748e47314c5d98c508e431c843918ab68ce32a6c0e2867098cf0f842604c659bee23322d8c3510b61318e01e840b017531862a7807303bd034e62980d318a1317e3c48ba28cbb16cc32e415798ba055a41aca9d0492075457e465d911a197219ace291c710cbe54d86570b2508761008335065d084e6908d23043a084a414caa1035e2e6a016c011001e00b225ac82909690fbe1f784b4905720a441544b187de20aa1e5c3cb096112861e584a08a7314e441a4c5d8a723862466c5391c2d11e623c88cc883b107446644999a8e1262459ccdd116515ee2bd8a9e982f) (ReplayFast.packedGroup 6 0x5cc5558a570c19336e00e801903193366011801f031921de01e886682432a74090887706cd335e552829707822e5a1dcc56314761d8c572410794e21664083410d954a0f045cb810d07712b9e2c28a888beb2aa416e8aa2809b123c02681548a632aa42fa8ae70fbd11ce0d48563140a14c211fc09f08e5055e11f8156981f2aa422088d0956f2aa42728c0e88e724242398ab715562a843a48747046932966528aa499ab25145ca4ab79542242440f8821156e16a42394ab795522adc229845512ad2ade54f83ed01a902965d080a482db05b45524935926a2ada239c65908e504de09b8aaa993f0274322465f993e2aaa1bbc29f06ee197c31d4ccf888a191455587430f5911ce04f8aa108e61a52666c2e105822a8a144c2890561330e3da83d499772a7455184ef007a105c31f82d701662b74147805e892312445504cb9853e0e2265ac25d04c2290454d458781f2157c5d7858699671a7c53547ed8fda218443c87e28d372a6c2f5864f0d35036639f8a3b0f95013602680d8995f01041804ca9954a0a744374ca5851e0e22644caa5080e01a41c44c7189de0c0a621caa50a9e0d441c44c35953e069c218407180e20f141c64c2d83521cfc33c8a9e8bab0aec2ea4c17953a13bc6214a7f92ae29fc1b34b9f953a1b245cf4b0b954229c439f8b0b19752d2639f8a3b0f99246651c89188b5f2aa4272843f115d0abe55184e50b5d0a1614282af10c116765a4859d0fa91a5e34b84ce939b158c2a787ca89d327342744c13955213c426844ad8ac628ec2564bff825e1b645504ab7997e2a7465587a7186923660d7854f0169235e46b88d9156d2fc60d481b90afd2f5e3fd87f907692f561cc8e2e97832514553451d8e8e147240bcaa10e7e205a575ce3716c9184e39f8aea866f2c3c1ba43318096161202ac0550c2508760fe81ff043a0cc419b837288df2a8c2778019003611ba5ddcc7106e51f3e2b6836d0b321f3a59fc4dd10992c6636c84d480cb019408d4ac19476226c5604adf954224743ac4ac7849218ac02480f30c2d2abe53884ac819301bc20a80c901712a0620b89ea87172a9458c838a83e31adc0f849bd9552239455146a1953a139c07c8871024e1a824c6c29d072518be252810386e618ac081444f94ea1ccc6638c4b0c5d1136227844d12ad18662778aa28bf33aa430c85f892b72aa409384e7191124665558a71111e1eb23f3c649140621422fec9751d2509ce553818f134e09cc2fe4761953622fc61d85e70cd51cd628087e484e709cc40447038c9218b236ecd0d12311b6e499863311951a863f38a9c8d27111421f87cc8cff019c26c465b8c961a52316c79719a917e61e485cf094106360c687a7153916e65558a5717a916461db828710bd156654e82491379138e32b809f0b4d011e1748046879b2aac51c83cc820f16a44674047808e2a7c083864908820be4590850f0fc9011e54f804705ca1924659440f994e0122126c4e3049a103a26cc0f915bd0f3642787ac877703c430b42ab97821222105c6fb02d9066e55387e115a9055e2ae8152820f041c54d41378b521eb2083c4d9088a2a9c1dd8aab14722a8c083804708162a7c0ab86db111e15ec3d681a903360ad415c8ccf011629dc3158bbb026e098403f8655111a2b342f685a883370eec55584d9088a2a9c51c810702ae223c3d687490e8e2a8c2058a9f1586011c53b82ab020e2a9c55183bb155628e444787ad03521d1c3a48a9f084e143c315813700fe01ec654891f04c22234497823511da196c0cd820a8557011c192855882af0eec5538107154613642228b3f1c3e18745558a391db63a0402381570776328455541578f5a2de43df81a90af62a7c3048d0d14ea1ccc20e8cf71a063464697800b104e2b0c69b8c4f096a39042c88e93194a102c37f8dc3079a11f453b85d7195632e45188c3f1d62055c27589fb1732117c706808b05551646227844d199d055e6178a750e66107467b8d031a3234bc0058827189e12d46e1847d05fe175c65580ab105e32e46288c1312ba212c3838dcb0b3e1c0c3a5815689b32a9c55183bb09b22aac08380470816329454f864905ca333c463810501ce16441c0888f14422a343a488e109ba15622c8ca9f0c92109c3af835b196515664bf888d046a0104476820a85cb0d6c17244d9808e329454f81a30d12117c172445b8492318a22cc5d9106d102632280d4879b137c194875487772a8c1dd845308aa0e5a1ddcaa3008e109c1ae840b07fa200404c8cb2872f109c1ae8b4c86e329643e342f792ae0fca12bcaa70d3e269c35d420b911a2f6a0b7c9f50e2905864a38692820f2a6c105825702de2aac5388b5114da299c5518ca5187e041c221845e820f011c23e8cab0846107400583e11972341441282e91546102c53b8ca51b86041c2228aab06c23ac47208edb0a1e2a9c7408a39170a18744ec8e1f149a0a2c1a2835f0af6117c569882b1c1a0be4045844f011e021c69b8aaf0fca3a4c6278aad09d6137c2eb82ab0d42256c39189a113520584617895c82c3058460b42ab9a1a2a7c6098431109610241e883cd04c62eea154ca7519710a961278ac684af082c174850f150217d409c845e841705bc5558a7105d227ea0b7c35d02de115422982e91546109c5a6416f82de0ba428785f517e22a04538804705ca))) (q (q (ReplayFast.packedGroup 6 0x2c9267fc4450896265a562cac515412f9603981df18c22f9267ecaa3165200e44bf4cfb928a16e267cc55f194d33d655182e3043d0b0e2ff840d058533ce51d89450f9533c61748aa899df279c28386c90e192aee222894515752ede5db8aa690372a9c4a3881a99db105c39c4ceb9546102c5d64ce9834208f43d54af78cae092457b82208c032a843da860099cf2aac43d8514983b34646974b17926a30720b7c6c902dd208e58b8aa68e7328e441140bf8e7202fa672c64518d92b9e1a28ae699bf297462246a999ee18243544cdd9546025c323851f051e2542287c50f155132ce2b187630711143e28782d716b9124e22289e70926267202ec05d153510ae2158ab4962f03ec58b8b6d0fb916ee4d386b30b75316e55d8a9e98772a6c45f8c3b18b51f2e2bd85750f95328e28a8aaa990f2a6c0c885e703d6218263ec945134931de06880b88d631acc620468f8d621a3a0a9c32502a531a655280730a9e32925a1c7d516861f724b2c9651535024e04981589847109c61146c3953a03e4361438b954a16141c546118be2184260ac5630a96197a607c79b00e61aaa5c1c0cb00de02e2436caa3082e00f4436429b954a0d1414d42b1884e0fea146c28d05610b9e5c18aa881ff01cc35582e681d303a407f4c0993ce14c25f4c2d70e892f765e48c68968f01fc585ca9b0f6a19544e84793846a24a442f41eb8c8219ac0f583748ccb228c4528aa111da2c2a2fcc29f053a2a9c45f89451011172e127879b0cca02ea0e1caa10e8a1d620bbca9d09de05dc0a841559d32211c2fc4153852e0c12094c88f144103d65518aa114e206a43ac86c9153a13bc32a87a9049e1b640d181a50a3e069c07a812908062a9449c89188253246c5a38aa681eb069c0d181a515462a8453881a90eb21b2454e84ef0caa1ea412785fb17ba166436c851f123624e43f28c950f5a15ec2dc856302a62d1c5538a21154a33841a2803506ce000465280f501de2b7c03a81c307ce172c3c9812902aa01fc0c48be8806b2a74551803518fa2c943f44b47953a13bc3cb80f918292c4617082350b491ae66048aa4846f08dc11186b890030a44400487790ee2a7251bca9b0caa24bc32049af953617c411b4925853e11f246cc79711a11c465188c0f12ad1c0655589450e2113a6274870090d7158c2af854b154a223c32f485b8bca1c6c28d40bf817e26bc0c643b5835e28da121c24310090ade15b83c107691ede54e812719191c1603988d8879b2aac44a83cc8b9b21442d2428185ba0a022cec657080e1692256c5010a1a2ad2198c331071903b61b3879701d9118655184ef007a044a1f2c96f1d250b3e1a884ac8587200c03a80ba83af027c492416d80fe07ca0a2c9291946208444d816d121a29c45508aa315520b743fc816902b617bc4f2885f10d60cb41678aa7128a051427884ef153a1b1c07e804103ae102c182829f058608f43a94145954617bc41089290ff227946518aa905ba0f941678aa7128a17bc41089290ff22794435885f1946226c0b6890d14e22a845518aa905ba295c0a287e50a0a2c444c9870511fd0f962058cae859f17bc41089290ff22794651889b02da24345388aa315520b742728a9f059e1b2c63a8a9c859f2a8c2058cae82db23dc0b642cb99660dd2161caa700ea01cc3b1899b18ee16720b6c16d07ca251455385ef19bd05b64f2816d1542328c551882107ca2aa416e816502b610643fc892914ae05a42f7899512861edc66f886b195e0cb402082c309e213bc1828a9d053e118416786f1059511862cd8a9a82db328c551882107ca2aa416e84190ff224a42f7899501fa21ac657832d0082139427884ef060a2a9c54e89291042328c20c8aa305ba1fe442d8b4715461fe40978145153a03f44f285cd008221ac196809f12fe22c4180829f154e13c411e816d08c12d1e14f8b4719b90f9655486d71542051465189290ff22a8c671841919ca295c44d8ce7190e32541f24ce782b605a43638a9c99cb216c5544ce385ba2aa2104c63904113386552834500e1337e5518ca310422aa416e84190ff224a427289e5195f2a8c42f886b01fa0cb46574c958352325266ecb9b047a1b4407e85cd0ea605b603a80730ec631dc0b6485b95462084222894510b62a9c0a284e50fbe17bc4f28995063203f402088b0994705940b48a09153532761e38e3484d709ac54d4a0b868a282a135c6db0c6609ac3374c958a5a1f1262bc07b18ad16362f889e50b19088612782210b4d162e4f0858a83cb2aac22581e496f30b745ae493797ba16622c5c9370b15120e214848292bb2aac5438b78926b29d449a40a192ba028454e49db93b62aaa3ffc7ff053e0bfa63eca9d006a02ca63bcaa50316064c290888710052bb60cb81930e462a6a4e9c609153d10ce2a58433155513ee1b685eb128511e623c8cd1083a108c6568cab15da334a1bcca9d154613ec4e9420b84162a721bbc37906ed0e5e16a8396914f325455444b388be229a1a5c34b1551113e259844e90af31f454d485590aa215a038c07115492f7e6518aa08a6714cc5554b5d96ba2aa220dc41b17bd16c62d88aaa96cf31dc554451393ce144a59dcaab0f962d9c3d645db8bb62aaa28ec6d50a39267e2218b3a8cd319a454d42eb85d6267a444cc9d1541214e4448852972b2e54555460d82d2) (ReplayFast.packedGroup 6 0x1ecc36089970f42171208bc17113ca2a6c2f88c8708aa045c000895698d328544054ba1974231a20a9c153154522e645c8aaa9a9f255c5184bff82622ffc54e4bdd953617c45ee8ab2916f2a7409384ef116d353675089b91d452fb65f68aa2944b026451244dd95460dcc26e8ae69a971b4c68f8cac95cf102c5734d3b8f4e319c6124c8f997e323a577c0bf1849185663288cd0a12377a18bcaa3064a34ea051caef01460ba404f83171a4a185218bc40b154500b653e83170059028e17484410886028c6a58d25030a117c551802d14fa0c5c2fb4d4b88162a8a6a4c7b50d922cb2577c4e515451e560a1802e809f013c3ca48b3954e1a8c52489c7176d194e329821d154518a620386288da71b4c62588b315de13022b9c57b0ae626726a3c94117dd297e2b4856f14bd259e1ba88bf12cd2b9e01c88b0950b167c0c68c2490df101c437404b871a012c54242b59896289c1f0422f884e007415a8ae68247048c1174c7b8abe2ec2620caa51496200a581c6d71881184e680828a891f2a8436b85928917130461243219a16309218ecaa909de31ea17dc48f1606122a179ca6d063a0bec17983210b8a184a449c92f1125184654d86550c210f861f08c4b11662bbc6334c8f9a82331c4598d1f195a319a62eca9d19561e9c6474ba9903a2ea2602c6fd1a0220941458c04840f081c55441359a8204d2466cdf911992a666fc8c5c8a7337e429c482d953220b2696ca991bc9175e2eb882c9a07175c6f2484b9a5a212a23cc4791a05341623c8d04801711e4005441d883a340a680c41d1a091bf620e800a8143028437e470781421c1a53ac0a11a011b4e53a86d28e6729d439943e187c21b4a699c4f113ce1f7a0b5c16b15510aee00a82ba9a4b24ec0c244e989d22a9a139c19304e534666928aa88b1316245544c8782e63462408c18f190d13ee4088aa0890305f427d444f889e120267dcd331541135e26b8aa8832b0ba40ca49d5825627524c4c989155133ae1778cea99ab335455545158a2a2aaa674cce9154132ce67d8aaa923324645554c0f849e303a06cc0d91555200651c8cb285a70b4c40043cd82e20f325bccb79155104a60948aaa96932d245554c95955615d40de83650a691a3e4a4868e910b111464a42218cae08820b0c88502c135162f2896497bb19045ee46118c222a6a1a0c34f0681350e4cf8d3e975320945d44d358962370a693c2411a4d301662783ee975330141f744b1896232b4211841d1a6a20ac1458cad084610746828ba9187e0f82258c4b1083a29d43994d3d953e34343048826896312c469a882b183a34f46824d4187c21cca69fcaa509ea116a69eca9f15522b0c68f8733187e0f82258cd371a6a12c260eca9f1a1a182460e4d3b85321d5269acd0d153e002c304882698c7158c2a585da8f9725143e54a15942a2a6a590c24f0482222250acb21150e287450a888f06c22aa42fd828115452c866318b21111e330c4538aa299871b546614d338daa1d6a661c7b50b19318e5548c6f1641311e1208c629643223c5908aa915a62a8a590ca9d143a28544478897112a2a6c55088ed15462aa46618a308acf159c623421f9642087c3cb4d2589de34923d7c6c90db2258c54e45dd8d6a1772003c7af000d0fd620582dd07e930ce4f28bc50ef60dd2572c0730a9e26460d88ae4843f2a8c14e821e821f0a44087455385ba154a33fc015001a30cc33f494195522a6c32a865714622a8a034c35d13222504034411794622a8a06dc0db0c2d013608b804c97431e245d040ed80be03b2244c9511539045e08b848893d3069c4f44d3184c2097434a4cd7954a0d1466b4d2f8042006411e862b00da06843b5464d8e861932654c29f08f93276554850716b92bce21385c28f232a7414b84ef15e51e363c88b3d0f19135e273812709ad31a67078aa50f12327262bca9b0bd61ed44b2469d8d3a31125f1c1ff078a315a477c6d909ad201600b800f00262aac3228ce68e9b311447785090e991c666348aa488b72a9420b8ca886ab2a946348c3286832f8c652433d80ce116a003c35506820cf41908719178e001a034c2ef10a2255c03487c8880b295c5a4424b8aba092c20288049313049c4c449d588aa27522c4c79712c50236555808d16de1622695c56d1555296617082e91901278632b809f0935067e0e0819f0a35237e1018a9e8f7338bc46f8e3086e327843dc8a6f06e1055658f81548a67152c29947c78f6a29bc52c89e30f8d18f631e8c6a98d3105c63443b5876a2a82492caa51472249231ec29f0c7905ae54e8127007a13bc5bc816b0fd113e609384f909ce25145534925924a18f2089caa3007a13bc20582dd022534a655085a915bd349e097822a9a4b017c3f24d1f997e1e9c6884c058516313a5a9c57316a51b6e14f8b8c88f711ec2428b8c8947234c36d42bb8a0e2e3c15d84a2926b24d43834c03853e3012294c4450af614a42ed49cb98062aa2103caa7040e14c44e58bb69a3b1fe44f289948c272514309482f880e0bda416c82d105e14246f14ab395662a6a68dc5f113ca1b5448e8d19925e1fd411a885e9a2f0a1c497835d1a25130653a84c089ab2aa427784d482ff05fc38a47c38f86212a689c8510ebd34466638c4a9a1f0b7c684c40b05ed2d0e5a18aa69a0f2a940548ad095032a8c01e84171502)) (q (ReplayFast.packedGroup 6 0x1f7c0af870282c7141c2fb82ef05e21c0a0afc2bb08e22ce2090caa9027a2a9c54f82ef0e0500a6071873f15522a6c55180290f3604845388a310cae1802090ca9b01c600a43648bde80532a8c69a8e9301c634dc5548e1f153a32b44f88127084610e430e8121154a383c1e3815f14e2390475888a714620d2c76d8c3f1d020f846178d01005232b42558c51015a05aa014cc2b0826313c305802882bf04845528aa3153a00f40af86570c51057e5518aa901c61cfc54e803d09de049c3d48b788243038c5548aa3153a13bc093812114e221dc65e412195462aa454e815f146202740908b6682bf1a9c071873f087228ec4a289f3153e1f2c3328aa3153a00f455484ef024e2a6c09480f5125e331c16e840b05420c044a88a51053e058c440858110c233344b884551012057c34c82348d4f2a8c2878a9c8ccb21cc5514439954621cc5534369954a101c1a28649133e288c4288293105d0d960058d3c83ef0da46a6844913710756283813f0cca22f421c41cd80fe2c2a071ca9f01c616dc55240e3953e2a8c5558aa91a462bbc5548aa7153e2aac44681cd03522fdc1be8d2106c60d9427e864501c6075429b41cd95560d745778aa71932331c1be86a7153624bc4468655153e03542228a4b155615d4351879b034e16d40e68c2912960db448b81f711b9348e518835d013a026432280d49a4306a4555857515521d0429a864500fa07344a541f784c207da64ccaa9153e2aac64c8aa915562a7c2ba84530c8a21ec64a807d039a252a64cc0d506c613f443d80e303aa14da577caa315522aac21f88d0906b2bbc2cf47b9987e30bc255441b89da106a353ca9d15522a8c0938aab06ba1a9c54f47a999321ea2353c8350b6905be359816e89ef1a9c3dc84f6805320b465c85d90051345657c805c8e43238c39586dc89ef1c8439342d985b213da5c6c07b078a2c1a27bc03d09ee0a445c6459197ae1642638cd1514ea31c4615469d9b9a377c34e48df9a46237c6904d51804600845f64d478316063c5b54d03832e06645b54c898032006c5f6446b886e2342233c46b08ce3222202caab128a1012663c5f1153526964a28b7913ce269455484ef007a2d9c089847d197a0a7c043827306ea0e54438824902b132f65548aa308fa2d9c0778d4e9973370c30a4121881613bc01e847d01de048226bc439089a28c21abcaa90a0e10dc26b4355954a06c41ab835496bb17ac2814b098b3e1cac38349b99d423a8c1b489bb137219ca1e7c3490b0a2c1a0b1c127154613bc01e840b05ba118417f829f161e2c220afcaa9024e13bc525837f079e147c03f8b5d02be05443cf86a31851057e0af8162985318941e78519185131c666c8a5a98d318544df4493892622ba584c375072a21c40a842fd954600f420b829d10da2c2417e4c458be22a6a29dc5690a752f665558a5717b1310e203895705d2061261bc74d1c250ad666382b497431cfc5554b65955628fc39f888714ae2e142ed8aa7088a2342305cd0d0c162a7a5adcaa305aa0cac573449389261f925accaa714961f6458243438e7e29c456042d185a20d0a5a1cc45153122a65a18563197120fe16c88a88c2b372c30a460b985620fa1edcc2b0c1506361ed818c8c2b34b430a42f795520bdc22188ae86972aa4272834a96a72aac54381108583111416040d99556251406c4549954a0a742a483888c6f15ec31c86368a6714cc5554b3789de100c59b4ab398e22a8a515ca9d06ce017c2ac498d8abe2632502c7b515652806551803d09de118461b830093e71a9450a8a2a812703cc0494025804a2a7c2438aa6928f2d9470f89f28df32a7c68686090df124466a38aa090df18245ad483f9a2a05563048bea8053389c41c8e3916ee2e040aa402797422d92012c14315422ffc0128aab14e2166c54d402582862a845558027004a00a41be883f0e921d1c4888aab0b5221bc4468aa492232a9c5558aa309ca2e3414f87ce90df01cc2038cbc907f050c5508aab14e22ffc3ac8a9a8b7311142dc474b8ece387c7114593954219542c9468580e620fa2c4caa90026003c095858883eb09840fa45ad8042007c00c824f0f3601222b8cdcb1a0511de0938b58863b2a9c4a3880882e721bc55241178cae0fca071c00f10f6038a034c069154e121c54f406980d2115429581730002354c5514069953e01a46348c6d154901a654f8173022e254c00082e1115e2a8c27884e5034e01a450c80fb01c6353a034c06915490b1e6e6874a80d305cc54f8c6d08aa00044ab806882e705cc0b48599111a1f6c5518aa5080601cc6214117953624445508941022e112c4f2895302e205cc2f885710f6a321c6a88aa3092a169c38482750a362a7c4bd831d0e7e28145a98aa5058e1b843748bf90fad0b1e5fc8aa70fb21f5440482cd058e11dc2d68378863b279455087b50be2112c24a870912f6146c4a085a712a6126c5008d5508960b740008685063a0dac6a94d55953a1b843748bf90fad354e16e840b05ed35460d38a9e922305c44f28a9b0be2321c5698aa28ae315c408bc117154e121c54f47b395421cfc4ac411782e2279454d85f1190e1fd408b895300022a8c1ae82dd153617c44f2840b0ebe1ecc47fc28710c11ece16e83fb050e27942dd8a9b0be20a0417b8aa10d0a25043da8495153a190447f85a71222) (ReplayFast.packedGroup 6 0x152444d8aa514e22a9c39f821b15460a7420b8aa9058a139416e8af500de0e1a2c8ce231a8e07a209ac3e1144e04d22a4c117154e2a945548b75153d0da60148aa906d2045c55385910e7e295c4438a3f0d2615222c8c117154e2aac6008aa286d3045c5548a9f06d22a9a2a4c8d11545103620683f28a1f0ea425044e9909211c42548e9288d73a1c23544cb9b86175a25dce35097512ce26588468907132c74d4471963e211a235cb1f1d35119e7148e3a88c7389c41d44499c4e38ea21cc81d104d101637e88248017002c41243cd9db61ca21e4cedb07910ea676d85ce87233b7439443719dba173a1b5ca7115550cee68a8a9a86630cc45524337960e164217dc2db166d0bde0098a24859f139427440e38aee038a162c43f0b710b065028a9a85771a14552422f804608ba150cae7154509ee0b88c8684d70d3c41f42698f1a2a82131c2ed0f29048e0918aa084bb0bec553420794c22aa2050c2070141092e276824a836306c44ea421582d20f32105cbff1279081e3698a74838f0cec5514117822e2aa209ac135189505de2ec8838827f337c7094117822e00a413d8177027e011c54e850f154505de21f8aab0e7e2e1209fc117005204fc555873f170904fe13d845308aa05dc13d8445022e04fc0148cc7153624cc2fa88831952049c3fc8a4b1546102c01e84ef16f20c04150895510c223cc42188811176325a0bbc95714622a8a09fc27b08a611544ab8aa314622a74351879b005209ec3fc8cc7153624cc08b885314961114441888d0caa23b40e380291536045c429827b111a23b44418aa305ba102c351879b198e114c22a89571266292c2228a9f09e205dc4768a9b0caa1fe439d8bf70f2608d42f0825d01fa04fc582417784d205dc1b581bd00ce1f220bbcaa30ff2114c222864505f20df401982a106da0c04430869102ed071e35d86fb04160974134873b0f2505de4408772827f010436d4117805204fc08b82e902ee09ec2298455154a0d4409f8c43022d05de555840506860d844fd413f954a101c13d8a9f005210fc231844116ea10141a18361066e0bc417b4117827e045c09380290ff22a6c4998aa5154600f4277839115660a8466388611102081c551811709de2a9409380290ff20e446638a9b12660a8442f847d051e09ec22a83511aa60b140bb81c6840f2aac51d8a570686269209fc2dd1545045e552840704f62a7c01482cf022e10fc220844316ea10144ab834306c20fca08bccc7059e2a743cd802915362a94203813f1556101439f834306c2085408b8600827f2a8c1678a9d0d461e6c01487f915362a94203827b088a114c22a844b06a2354c4ab811707fa0dc409f82c11042020c48088f3103e081c09d82630ac6291452482bb13ba2a6c499896d04ba18c4224826b06d90aee3ee829f073e2b42131c9dd153624cc5528073176e1f5c3e8829f134601744b6825d071e1ec415d844904c50b0609f802915362a941a8827b059e101c08b8a9d12661114103858084d718d4337426391ae0ea212ec7f9153624cc4b5826b117d081e552820711660a7c34242078d462a9410380730581081e54d8933134e0974420413f95362a9420382cf06a2045c13d845308aa255c5518d5308962a7401487f91266111454f84f11382271c21c88210106207c5fb813f1a620a84430846700660c0c43e820704c606e434a4467903e112c2298a9b12661114322887b06fe098c11a88ed0d1e097221cc02915361fe44998aa512aa272c09e82f910f6171a167c2dd1545045e32a811684f72a8c5b38029154609ec5b282cf0e7e2a7c0d48ca2859f00a413d8a4b15362a8c4998a9d0f361a8c622826905ba10e454f8c01153a1a8c3cd88531496206c47682cf041509a654d86270c661d741348668859f069c4a28ca284f72a8c5b38aa305ba2a6c0148a9d0f361a8c21c82cf15561cfc51d88d1080a32cc4a288a1113e0d8459d87d711b623b43af8a6d14ce26844d1827b050e19cc3198cc70cd10b3e5528aa308160d4454f82cf05ba2a7421c86a308ce2edc14f868488cf2a941a8840b00e6152221cc4f1115d0e4616e8c9c866f119c3cb4305953624ac5df42c191521f5a0e3ca9b0caa2a8c277803d024e00a43fc892905c2208411a830515ba21b455982a105822264310863514920a7c5288861038e0cda182ca9b0caa2a8c27781270ff224a4170823515660a84160863510c22b3443f887d040d05de4a48aa3153a13bc01e81270ff22acc150899910c205dc19942d1853e257c18242c5954613bc01e8127198e00a43fc892906862aac17085af05420b041818add10c221f4528887f053e2a6c4598655040e2b340f58635133208d215dc2d11479098e54d8655153e1fe449489c71382210410386bf1599097654d82c50d8218cc334420795361ec442082d11339075620b8be682c72a8c14e8cf482bf027c1ac413b90c22d844324029955200a454f825d0276232209cc7230e0d04c6552829310ea0e641c8412189ca2a8a071c263090500a655480290a0e038c0908a3b154604c453884d7146211ac16e8139027a113404c81d5040d04c60718aa902be2a6c55180290a0e2f7c0b1813109ad075614f84b282c71cfc32a81d482bf2aa454e80290a0e2de4551412180522aa45538437153e042c2bc850702c604e409e845f0242))))) (q (q (q (ReplayFast.packedGroup 6 0x27c2a8840b133100b655482e905ce110c2fb840b013e0614016845e8c9b295c54f8a3b128a2fc45cd855108162aa404f89988987130c29d86868aa32a7c554809f1a4e2a742cb8a9b108e295c44d8c811212207c11a8aa30e86193444e8ac1154a01d45538551152926661748d248ebb2a9470781e90eb9253e4f58b248e1724f40c784488df72a6c0fb86fb13751a3e3a1868e8d9b01844728a8e8b2b24bc2f88c5514f61fbc50485948d1f165c2cc865e88cf09844b543079c1a2a943c4846717020c1c5d188a08c9b19341b645958b021a3c0f54223925e17c4552888f147e09843858223129e16522e8ca510ea911fe03e847e86d324bc2f8859713ca1b3411a827b10be0da42e84223925e17c4111896b135e1ea4504413f9c1a2a9470f813f1d4226a4751484b9572212a4c4c4f105fd257e54e824101662a045804903953a32ac69d445d943e1c3422e8a628a871b243da885b0b6622fc4fa8b5916ba146a279c41f09e6150a0aacd0d153e257c0aa470b92d6240c62644499c3e383455289bf08921c2c61049718c3a20e24b6c51f164924f670686150e6216467068aa5137e11242c8861a84b3319c190404d954e139c07c804d04b11f0e3e1883d927a277c41e496b953624bc63f46af9c3e0f1c357495f991e32fc54e8cab0f4e319c41e495595522b0c54f45c39c462ddc5c085c29293388c1e4c44907911d2e19a874b08cd15b60a2856c815301cc6838557015122e64808909117124f661f83e118e22a6a072caab111e03921e4cc79079124a63cb86c491bb10fc17348d391a61e32074c05f01d1236e547822a879312bc1368471079120966eb8c7310491afe30a85d916ee21141e686bf0941235e30a85d916ee21141e683cb0d7f0ea441c86bf04d922f64b98b0c916f07a441acd511a06085c41a48b3842e167a2e1cb71110115a62ec8e23137e2ddc5b88c790a1f11ac28743c990720f242e1450f9142143c74984a90ad1229e74988a69103316442483cd11020f2a454c8390751002652980088a1f12cc28748a79c1a1a44711846717020c1c2f488a198b221241e684a111030ea429cc839107622044f6413f9bae2ff43988cb90a722ddc42283cd09420ea441c826d027e2e022f4ce0d0d22388c2f4450f879a20e4287489f97022266136883891031874741487f88f2002a43ecd050015129615a8d04827f26fc2248e2f1c6227bc71188e9027d040e07b801f00361294081484b95062ed2190c3db02aa0c8442542179aa2322410b48659c3e0f1c41286ff104d1d763c487510eb920fe4df87510ece20fa2f4ce0d0bd11afe5c089bf08921afc432416182c2140a3d4c7a91549211e4948d1c904b375c412881d9b861cc2223cdd7183e211a05fcd0d153e2d0c05f8846831b176422c86151c5e38c44f7818d0c150d8e1638c3685a7111c1b182d28e1f20745e885388bd321f40c985e88d23375c34841f18be2178c0f8870e90fb38345528b71191617a66eb85e882ff05fc384487389523a4c4f6477b8d9a2cc43bd42b185aa0ac2432c2c7186e388a423cdc30e99210e6e1881a9083370c61b483f9c1e07a236ec3c7103900ee315821d0075113e0f483d9889e1b746e683d88207006c00f810285ef003417b42b5991e350415a483b9d5626da1e4cea9079120e675489b6906f373469643919d620e421e6ceb10799118e64884628a7314e423145d98bb2118a413cc91106d209629c8836903b14e441c44139856104a3a6c74d1531206e3a68e1490071114268478b849e08f43c544d789ae2aa214cc299199510f614c843c8e531ca45554325864a2aaa16cc2d915451ffe25a84ca8fa3313c5d484ca89ab017c26a47c999ee2d7c53c8b168f63279c29847a98fb231023cac4270c051e4e55484ef00be081a05fc0bf085d1e363ff8802826b04d42e74777916e0dca1c5caa5068a0e2a2c1caab14e2160a3b9ce1f078e26fa2bfcaab0afe1f123aec3c718f104de44b81368eaf2aac52b89451472221c2ed457f96da1eea05fcd511a0602fa1f8c42707e10146028857e8db71b6c55445698c3a2a9a29fc53f0ad214d229dc53f0a751d461e38334822b07741c68115071108ce04f82328a1b011c656402180322a7c01088e115c62d3a071c50d01c51cee468843715511cd627a840307f91ca63a488a10f890a6e54f857911c1040e011871f0205028667b8cab0142274c5f54071954a0d142af807105360dca385ce23191207a237ec98905d22aa2192c88717290a6655184e505ae0a6419287e28df718cc2df46db80be258a1d1c3a301290b96220829105c9122e65f848a88a3186c27b84508d7f33dc4f783d111be2a12353cc4f1972237c5f54495892a2aa234ec19b0eed1a662de8bdc89172a7465587a709151a4634e8e128d1f279433a468584c22d020afc34502bd120e74484828ccb370c0f046318ea22a6a310c61d08e10f7e550823b07bd17a65b88aeb13de1d5c3b245e18bd21c2a2e7c7331a95160e55588a30b05171e551803d16e50e3e682828a80df2a9403783c5071d170e1d484a08b730a1c49785c28a87150c12145499552137c39a40a9954a02a4509838e86d328245dc42df88160b7c1fe41179c462dac0f440298a9200a41b48883022e2aac5388110822f045c5538aa9090e2a7a2d7ce0d03d11526014811706d2) (q (ReplayFast.packedGroup 6 0x18fc0a6809103f1086e127802d154200a454d87b515462a7416b803d15660cb456e828f053e0bf455384ef082e017c68c8cbb0f3e279c1ca8b8308ba30ec2df87f1100e230467f4065805a2a845518aa5082e036416b85b7154a2a8c39f8a710686226c553829d09ca0b1410d806485c700b455086550f6a2a8c16b84170e7e29c45e1880d17de2a7436c824f007a11bc3c88adc81b32aa406c8aa3154a105c0168aa105c60d6416e8099013a195c1fd8287085210840968aab100a19143a08368825b00b45508029153617c43da864113ca2a8c20b8a6d14ce0c8c3d98a9d10da00f42778add08c22a9c559829f051e251451d876114a2017c68c8809161e04b455e81eb0a261db419f42e381b200b45508aa514e216da115c2db05c6191444540d981b22aa20c6caa11a36164a06ccaa50b6e00b45508aa3154a0b7406c886d153a1b2419c40d9954a08ac1978aa305ba39040168aa10e7e383c69a8dc3005232fc69b8aa71d0218744a28a3b01b22cec6868e1f153630fc3da8c8f185e205c1c78a9d195a313c01e847d09de2acc260883d0bae0a7c1478337031a1a9c36c8b770ee62e0423883cd07960ea441c826d0bfa0f74404432f805a2a8439f8aa3065e11541b4422b9546116c552802d15421cfc55380290b6625144f28aa305ba08ac55182dd005a2a8439f8a3b0b66105c48880691282093c3cd8a9b153a1ed42fd8adf038600f42778119126216641bf8b83006a333a115c7010b0622e44528599123a125c1154369954600b455083591aa6195c54d828f0f6a11f44ac8a9c86472a8c0168aa114e20d6416e80990cae2a6c3da87b306462a72197caa106b212541974339805a21b454e8bdf15350cde54e803d005a2a843da841711120f54590846913d6204c02f8790864711f41478792861300fc19142e7983e03161b18bab03d101661eb83b300b6016406242d581662c92128c5f316290906551840b007a0b5434142398c361c9c5fd422b880e18442d2422395361ed431841f194f62a6a0e9c281154506e654d85f112d623e44e741578206296a05fcaa7129a2862016caa3017e2f3c551802d02ae0904554809f025e2bf40e98c46805b00b455141579546055c5e780be836b2a9c54e879b0d92064c0cc8b9f0ef6150c2228d3282af2a8c54e802d955225544f2802d013e28c43648a9b0c221954410881f12121d3a0aaca9b0f6a1a62098ca9b0be21ed455286c9146e18444fa87e1061102fe55180bf154a00b4555873f1552027c0468a30817f00b45548a9b1556027c55182dd02be2f0c54e812f007a13bc4af40618a7e2aaa016c02d15560184414407d91ba2aa2030caa902862a7c0168aab037214543248644805b2aa404f802d14622a8a016ca9f013e00b411e822a805b2a8c2058a9f005a17d44aa8aa9013e349c54e85971522050c0a0893b13322a6c1fe8a0d085227942f88061154a28fc09884e500fa27943bd8e2f1c62186c5ea839b073a23a438d836903e20dfc49481b480fb02fc0dc843f09e62fd42ba853d04722ad40968755053e0a44547825106fe01f403a8369046a0cdc4748b62817f2aa4551840b153e00b42fa8a9b013e349c54e8955152226644f2877b1a7232fc65584230f4e34441c78c4f1c3e375c6e18c3f02aa018449e8aa5180a175c63987311c1a32e4387893b0262055c54d895513ca17c413d809f081617d41fe82871a4e2a742cb8945017e0984111859516fa1d0c45c41579d0612bc0ab8aa909ca165c54d89e50be209ec504814315222a7c21b85d50fbe2a3c0da849d06fe11fc233836882af3a4c2cb85f104f628241fe828702ae343454f8ea11d4626cc25c8723150607a47118c790a1e12ec3b28b93185e10ba0abc9551a722a7c554809f1a4e30fc0aa8cbf1956108c54e87a71a220e3c6278cb91bae1cc40ab83c91a06306a0abc9551a722a7c554809f1a4e30fc0aa8dd70e622a6c2f88cbf1956108c54e87a71a220e3c6278cb90792388c0f48ded0a7607aa098c061154a28fc4aa8a9f1552027c6938a9d0b2e2a8c2058a9b133227942f8827b14122a445538945033602fc130896b165902fe04f8ce880c3027c5548aa3081600b44cc8a9f0bea2a6c4aa89e50be209ec6938a9d15221dec69c8c3f02aa32fc65584230f4e34441c78c4f1bae31cc49d83fd050e30146e185d710ca1b3403083c71d262a3c1738131147e02fc10f88750ff6130c44940bf947e255454f8aa9013e349c54e8597153627942f8827b141234e461f81551bae1cc465f8cab08461e9c688838f189e31cc0168e1f154e3a044a2861d03361c8c6178545017e2522098ca9f005a17d41738aa315520184547828f0d9a3a4c69c8955197e027c6938cab08462a743d38d11071e313c6028dc30bae102c61f81551332375c6398865153627942f8827b0e6224ec1fe82871c1e32e40ab821f10ea04c43fd88930ac6130a0abcaa71d02187470783c7013e102c54f85f515520ff42148a0d1c3e0f2471181e9034201cc0ab83390472242a2a2c9550f4e32fc54d8723187e2a7c69c8d0d085e17c46eb809f10362e4c6748ded04c207aa29dc26119d1130e4ca89090d1d0b9e5518aa900c22a3c147809f081624ec1fe8429141a05040a181b90aea191411c84c30cc214ec3ef87e30a8a2e42016caa30aa21934553802d1552) (ReplayFast.packedGroup 6 0xb45508aa915462a74364879b02c22a6c0168aa10f6a138c5184161805a2a8408e8aab02961cfc046414b954a0d1401a412d82fa2a6a08ec35d006903862f08a8a80cb211463c806481bf1dcc02d4035806a2a7a032c26d07220382030c3cd00c100d65548aa3006a23d45518065006a05845558a9b005a2a8401485f11986279416e840b0f6a037454e84ef007a0c0465f8c3f195a319c08984a5191e1cfc06f8e411a6a370c69b83fb07e60a1c08e8099013a29445ee8c190db21b5c49c891b0826081c3f28b5317b21e5c6278e9302962a9c74085d7025a182c09f4161954600d406f82dd081600b4550802907f60fcc1438099013a2a6c32287b5092a058401e84ef181214c4180830b0be203920b0c02d15422a8c01a840b05ba0fcc04c809d0c8a2a6c3da80df153a1d044ac40e594a22f7206fc2dd081600b4550865707e5031e4df807d908a2e041e6826d00c322a425040359552019455180c7006a018403e8aab087e14ca03ec02d15421cfc53880e50b120b4c1cb4061806a00b45508a9d0f36037c555843f0a6500d60168aa1036a29bc5348065006a031c03e8a9b15460634555857500c200a43da8aa714960b5c205847d120a109c6548805169a23dc23780ef057217fc5f48a8902c220620dac0c700ca00b45508aa31536164c0c68aab17d21154229839680c32a8c0c68aab005a2a74030845308aa0e5a0c6c02d15421cfc53880e50386114c22a839682c3063c2f284d30a35038641c8371094101f6551802d00ca031c16b80e11536053c555843f02c201f454e4161954219543cd87410c01053e55088530caa220c39f8a71147e123c55f40e195460384032802d15422a9c3ab8343005216cc52580c7006a2a6c429814f08a611541cb414f8eae15d454d892b0caa1ed454e84ef11060b5c60484d117d214bc6358133053e21ec000836d18ae1a6c3588225038a231439b85ff065a213206cc02d154200a465f8cad187e319c6478d3701b10386032802d15422a9c3ab8a4b11062a8c06382d7006a00a43cd86a31536195430080e1007a13bc3a0844508ae150c31388d281c32a84364879b15361ed432a885b0c0224ac55386a30eae16cc44181b50a421d0422284570a86189c31987a90d36140a063c0c71556038421f853280fb2aac21f807d18d604cc148888a81c3031c555802d154200a44f2803500ca2a8c5538a4b0b66197444680e1029e00f42778b470aea2a6c3da892f12d6063455086c916fa05820c6c1bd07a60db40c6837f045506f636b8b7c831b2a6c2f8892f0f6a27941b686250f1a0a145ee86d902a218f439288f103d6218a0b0c6a315421e6c525836d17ee13ec3128519034e07d20a7c065154e22340168aa1005219744f28a9d0d922a6c30887b5104213ea070caa305ba031c5558065006a2a9c0708575005a2a840148b47154613bc01e888d0cba292c4f28a9b0f6a06342f88593091e13ec312873d1122330436c878d04aa102c3cf80b306022c94392833307ae2f5c09d40e1805a2a8454e879b158a2a6a063c065005a2a8439f8a7101ca031c21f857513d1031e0168aa100ca29c4488879b153a2a8c4478a3f0e7e2504205879d049e2a9c4a282f315361ed449782dd126230f44a88c0315f90186550879b0caa320c300405b8e62387c38540579b8604fc551403595522a8c01a806505ae07e456e838304f62aac02b81a90aea14d202bc27b155600b45508a9b0caa1ed40328aa3006a0b5c0fc8add070625640708269049e053c55181f9007a2a6c0168aa101c2105c032803505ae2b741c287b504d2093c05c85cb07060bf42378ab304f62aac02d8aaf14de29a432a8959083624ac10d81bd00ae018429a856f018d053e2ba8c95171a32ea070caa3006a07e416b8add00ca0bf420b846f007a2acc13d8aab00b600b45508a9b0f6a0e0c557829f154e292c2228b0f14de29a432a837b0b660cb427786d90dae082c3f283d3061a0c4c544892b0a0605843fb88f111761cdc61d866d0ae601fc1de405b805a2a8454d86550f6a256420d8aa70b66292c1c2829f09de00f420b848f0f1e0954498879d0f3e02e4059814f0f22016c07080fb072a297c1e787c71256140c61d831c84f72a6c01a81f905fa2a9c0168aa10e7e29c46798343171a0b8a0fcc02d15422a743cd85b701bf2a845388910806b2aa40168aa10052279406f8065154600d455581f9167a174c54d857504f6111422a82c505c2147c308837f1a350b160168aa1161601fc54d892f0be21ed45538a4b13ca2a8c01e8add15660a7c1bd8a51161e2f5c0f5813a84f707e401a8aa301be13bc032802d15422abc1c18add19ea0b6c44541f99546037c277802d1542279401e841715361ed432a85930be20634247827b023213ec36c873d19821e7c12a82dd17060b5201acaa301be13bc01e841700ca00b4550873f14e203944a089111596093c54d87b5031a0b740e1811912620dfc3228b830069070e16e81c281bf00b455080df14e216da06fc02d15422a743cd85b7122101960328aa881b334343e1406581b22a945518065173103760168aa10d921e6c27183f280cb2a942db802d1542036455280dd05fa2a9c032873f14e233cc5c682e3153503765528a9d0b6e00b45508bc31535031e5518a9d05ae00f427784170b8e031c07080df01ba))) (q (q (ReplayFast.packedGroup 6 0x2b0c089824b080e01cc551847d01ea13bc01d838303b90b4e12481270cf62eea162c09d00862a6c1628a9f034e15d40108113193609ea162ca9b05a62a6c54f8ac301ea03e455380f305e20274021837d049213e4162811285a72a7c13d42c5953e29c40148373009208b401085630f9617043df42bb805209241b083eb07da0d745558a7109f22a7c56182bb00862a6c08980f504f603cc02483730ac608ca15dca9f08be03ac54d827a855b00a41248aa7022603e4273862d08ee019c20842a78492049c55182a701e62bf2153caa302261dda140caab14e2096612c8aaa84f72a8c01e8113006a09242778ac3024e05644388a4f034e09a607a8aaa84a32a9c3248796804b2a9c27380f904920ba401282eb0062156404e8a9b02b21b240ce87b504a107560ea8aa484cf2a8c16b8a7684cb1dcc224423b95521e9c04f8a9d047633646688aa309de00f416e840b129d00264f1800884bb28b455542599136335212acaa50a9e0d241c64253954e251456a4237884a10aa119c7bf0f5a06a4116c57b0041088e5ff86c90451033e06780171556004400a864509fa035454f40cf94e22a840978ba5153d032620a80c9019e02e20f8cb410b29075e22089fe83a7237c5f541af835e07c43428a0883730a5458241af8cb219541164155847a08ca05ec9e5153617c43da8a371a91012e0258aa880f32aa4025c02d035e08f404f80bd154a0d442a7840718c201cc38281d7027e01e402540bd817a121c54f40bd954e06bc1ae8155097a06e454e812f017a088c4a28c5a817b2a6c0dc8a9d18de0d7405e81d30be2094c1ba8a3705022a8a111c25905ba2a8a0dccaa7035e0d740aa84bd03a62a6c05e8253153e09743248c6d0a2a066c50a83750372074c05e8aa7035e0d740aa84bd153617c4129825d03360dd451b8281154506e641481411a2e06e20aac1d306ba2a9c54d82650be202f4129809f088a114c22a89e502aa074c1ae8aa7153617c405e8253013e04bc1338aa3148e0cf412a4155953a088c5a08a9f0c9215d454788511a2e1534414819b06ea055451b817d0b3a1f6411b4255995231bc22a8445153619144288d17006208dc1ba819b04a908de51b840d046d099e2b18a390b6a2a7a0e9c35d154e2a6c13285f1017a094c0d7819303a6111422589e50cea1acc4d3868d168a2a742bd8ca91012158c51c853483a72a7c55381af06ba12f454d82650be2094c55389e5157619d44d3868d153a32a440441b98372074a132cac3153d02f605e8ac3153d02f61328223153a2a6c0c7819104ce2ecc11e809f017a2a8a133c26705ba2a8a133ca9b0bca094c1328a9110521e0c335809f0b790996132812f15361794129851b10b61cb460b8aa284cb2a6c129885b1539094e04f8253153509764a28c5a84b3304c5564255955a144427883dc84a709843da858e84472a44364882883eb0f6c0fa40b7954e02dc07b825c820f2aac4a28599080e041c3df87db0e7107c632c86550f5504de63288cd0a122072022c137008a2a7a0b8c9f7182501160c3809f005a08f454d85b9028223241308ac303562e6c2038073094e0e04022864b02fa1fd40ca8b1103e101164f28aab128a2a6c2f88187013e16e40a081ab1736101c0398381047a06541a280450f0a0962022c17116221d2402288b5066105c654d8aab0356088c62a87790d92247454e80450772197a09bca9f030e05040d5809f080e2e6c56188c9153609842dc81370f0e1e144f28195068a096209bca9f1536061c04f85b9028223241308ac303562e6c2038aab14720e04129894513ca065409b8171112a2c44405413784aa056c09b4259810618c212ac91d162218c2129c77d042a05f20c3c1410356061c5cd424785161f42098c5f10d921c344978131050a2f720c3ca9b15462aac5528ad3153e2b0c51c8141030e251416e8013001e005c48c8ab703361dbc32a89e512d63522118c2350b29021607380851891061e54e84ef10ed02460588091030d08ae2af8bc1139908961a289fc8437093c11e878e84170f8465f87a704b1081e5528407070d05ce552829302e508161b68a0917a507e60d0823083eb274c24c41c585de2ce2021c2f1027a010a0e1c8430d5d031e6108c07018d06d605e89eb0ee9063601b8c7682a31b2436c8c8c829b2a74277803d029902ce54e8249154600f42778877016625b40a841618ae238345528e1f0e622d0c231805b03d22e047118307099a22845c98b711c5e38c41e884f719a61c820a5c54b0cfd036e0298308816f02dc06d413f954a101c15d4029805a00a4550411d887e276a06cca9d049200f4490408f907221cc41d408d983e022a032c4af00c9022e5a18bab0e99021e65f8902806b00d45518aa902c202343b8834b005a2a840148aa3023a2aac01a836102c202341af8aa90ee2036454d87b505ba00f4277840b06020ca4193846f08fa0d141ad81130e7e2a9c1538945055a2d24133857b1452353c2688d190cae022c043808f0a16256457e8253048e099410240d9806a02345548aa302c21dc41a5802d154200a454d87b51552058404680350ee20d1455182dd1c8213bc08e8aab02961cfc69a8dc3197e34dc5538e811462081c61f86571d26323c4ac8757071e313c61785d701b204fa046c02d15420474555814b0e7e02320b0c11d1556) (ReplayFast.packedGroup 6 0x35c35389cb137e095c08b806481d30d7455540d7954605d442c40cf88162a8a052c65900762a7454f8649014a195454d40a59542024c11e81a1153600040d74093954208f446d406383460eea02cc789014900ee0128c75153d009601d8aa3081611bc01a8063155629c40868025128a2a7c067803b1546102c23780350226018c0868aab14e2009454f862b128a092401e84ef161601fc2fa81a9158e158c12c87bf0af6192454b81f300be024c6118058819f197c51085630ec62a94061838a819700d423d840e804b00d41248aa309de17d4205803d060200ec237811300c62aac54d87b5154e009407c82d902a2032c0d48a9f08220944608806709ba03a41b340cb81f209245388655126220344358a43035a2e72061c24901e630b445a8bb08077030c0318aab14e200ec54d87b50caa2a8c23e84ef007a03bc065809f0132255c03b805f10ce08fc2ca40cb84922a8c27785f5081600f418080c308fa03bc0898a9b007617c43da81b5067a27ac079805f016605440ac871f0a35030e54d8b0b01861ed40318aab14e2195410689310bea2a8c27784d0818700ec54d87b50caa25ac49789e5037a018c5558a710bea030c4f28a9b007617c43da8d1b04e9030e55180b1103e2b5c69440b1953617c4497886310be0a0c0f540778e8e33ea031c077019e01dc54d803b00c61ed432a8119049204342298455087e255c55389e5153e0d7432485b50b6e010c02f8563026200c46548aa30186102c06580b280ef2a6c031892f00761ed432a896b006a0924025810d161601fc2fa8a7100ee2a9c058845308aa1494296852b12ae279403481b3037a16a4694836700be1a540f780310c522a944928aa30226106442680d7036902c601d806300962c2c2fa80b1092a2a8a058ca9b0be21ed432a896b101a08343a382350f622f8203bca9b00c624bc01d87b50caa25ac02585f509ce10fc03489e5123606f42d4880c80c700d4124804b15361ed432a80b1154e2b242a5814b087e03e43d7835d00ee20340d480630ed20902058ca9b161601fc2fa803b03a2083409983810362115435b80b1033a148c5078527153e280c6048b0313260db43fd87f7127d06760998455002e003c6738a9e816304cc22a803515ca06c407581d1035209244c880630c2e02c429b8075154a04342fa8925167e2a8a099c1d10266026404e8ad907da0fa44ab864508e606a4376829f03b206742a78aa5057217d45858249021a01fc2918a97077a23142ff899b15462d5c4268c2d010107663228c85153d04ce585807f06ba109c0d982df154500be099802e83a307442298455072e2a8a0e8ca9b00961ed40e8849515450746406819d86ba035454f40cf95fe2a7a03bc43f13b61ebc0d4849b019e1b6a029caa308fa044c277803d051e0c0c344836700a603ac03b410d9616083c480890711f600ec54d87b5021a067444788a303ba2a9448e819513ca18c20cec10d15361ed4482890706c22aac025881519f60f4c552892d153d043601d8a9b0f6a0434138858c821b2c2c03f820f021a2aac01a81a90bea0674585807f041e0434555836106fa010c54f419d86da0f4c0008aa5080e2b942d8807304aa255c1cd8a0a821b2a6c3da8901120e23ec1b0888f1146226c3a38aa50b52120420380730bd601041248c2d0cd618a45c1818d07d204341b9405995562a7c39f8649154a09240d48aa308fa13bc205803d053e11bc180863f00923044606807b0ac62a9c075805906fa0d9c5468a9680b32aac39f81a9153e30340758c11154e192421382490e9216a442780010f7e017c1b389570af60674161830f00b1072e61786ac836f2e340ff857b17c905e607c8c7a80871924204403b8bea00ec3248a9e807700ec555804308aa2d9c55140438086102c551404380762aac15d817904c22a7c06a81a70aea114c322891f0042255c0218373022505e615d803b155606dc4c281d1153619541248127125e2a7c06a80e30aea16d4229864512ae00c40928a0d0be605e448b894b03f6072c321815883a313b42a341b780762aac0d38a9e82f70274021403b94e20b1454f803b154a223c0bd8563049606dc54f81d101e609ec54d41d194e22a7c01d8aa5111e05ec2b1824b151a00842fa824915362a8c13d840b03a228020dbcaa7055a0b620bdc03b154a223c54f82c5158629c415d82db128a32a451c817b005219242fa824901f2139c243862d0f2e11dc094828d03b105ee17180fb01e62fcc54d824b022619545528a39128a20244d18619111e29c454f8a8d005209240248021000605ec45f82d3036e1b7c4e3890f0b1622ac48942e3953609ea16dca9f0c920b14553862d05b1092e0d481a70cbd07660d4840e80770aec0398407007607642ab82ee83b3076401b817b153e0924039824b01c617d416a82e305e6140416d84ac85e7049c3f241d980760aec54f8029058a2a6c12480730b0e2a9c4a281d904f6101c0148073049219e42c28b97053e04542b185f50c9203ac5f9836709e203bc45742ef87860e32171c17b0492138432182db915a080426d42d5803a006c06441d9857629c454f8029153600ec12480730b0e2a9c4a28407158606a416a8a9f00522bc40d4824900e629c42c280f303b2077445a42d5871a22d40eeca710f6a205449b403b953e00a454d80e30bea)) (q (ReplayFast.packedGroup 6 0x3345a880a6819b00842058b5b04ce2a9c14f88bd13b1029e010840b16b6099c553829f117a1a2a034c6f906c5015632b80a7154100865548a9f00962a844a0810d128a04c402a8a9d1536008436487b51156169c3d081a713ca17c40a3870d0dd21b842ba8bf90d750086010813d15460b74457402189e2015454e813d026204344a2804b1542250401089e50d922a6c2c585f111561ed438685a70aea0d743d086e113d20cec35d40219546069c082813d00d20b7426f84eb0aea0d746a7856701c60a2401083ff0302096c12281fb04ee03345a7410593ca06ec09f81051546137c27582dd027a01a42ba835d0ace038c21883fe827f015454e810d026228e4034894500962a844a086c9027e131455184e5033604cc143835d0ebd051e54d858b15f230f209fc4f1028e015454e804b15421b240dd813d021a04c451c89451282169c3d08799027e1ff459980fb03361aec54d8af90265051e0258aa10f6a2a6a09fc055153a012c55086c90d6e309c54d405580aa0b745514055827e04ac0dd8aa3006a044c205803d09de0c0412481b101d62cd46068054827f04f4034804b154204fc551840b019200f42778301028e2a8c09e8b66828f30243a28a9b00962a843da80691282345c2f88bdd09fe294209fc64910a104f6034845308aa14ac6a98aa282672a6c3da8bdc819f003c00880ce82632a941a880690c9231b4672845308aa033e178882e80d3012c5508941007629c454e864900d2121c01d8a9d00962a8408689451472066c06780bc80d32a94203854f19ca04c454d837d00d216a4364875a82630ba41ae8649030a327c2d5411995361ed408c4117854e2a72026ca9d04920132087c2a9197e34dc2608320821b121c5534107954e28e40cd885b059503be551840b087903a60be8bbf06d9039e0e6880e8193003400980990aa502a63a28aa281132a6c5a0823080e31eac11381410c8d01be54d8065153e2b0c55080e90e8e1d2411a806f111e01c455380890b52213c3fa8b1281132a7c01d8a9d014a019456185f5154229c406780e90e8e1d2411a892f00de223c3028419121e245402386d10bda03f44558041154e162c34585810b9229341688b0c80e32a7c5618aa100ca03a43a38749046a29c4037888f0c0a106455185f5014a00ec54e84e500e22a7c5618aa100ca03a43a38749046a29c4037888f0c0a106455185f506fa00cc17f829f0f9d01c63818001175a16a44768c9280df03a40d48029153e19245528407068a01bc2af81730c5a329c0bd807080df2a941a28407153e2b0c550806501d21d1c3a482350352029401d8a9d154e02241ca8ce100de00841168563053e15e44a287cf04a609cc3688cc881132a9c5528345005201cc203892f153e2b0c550806501d21d1c3a482350352038c32485f5014a00ec54e80ef0262158c5538aa5125e2a7c5618aa100ca03a43a38749046a033c01d8a71014a2a742c58945011215ec08386d10bda03f456287a10de21bd461e87d681132a9c0328a9f15862a8407481a901c602240548a9f158600ec54e8065003a006c552855d0aae01cc2038aa101d21d1c3a482350352038c2fa80a51146166447685ed01fa2a8c0208ae9021e252c10e81c90602032434340a981ce2a942ae8557068a01cc20387470e9208d42fa81fb0392045c2d487db15460f9c26f80a881cf2d1c4a54089954a101c4978a9f15862a8403280e90e8e06a405280890b3217b45518cd70c5604345a7408980ca25142b180ef154a101c49780e90352033c54f8ac3154202942ed8133153e2a942ae8557068a01cc20380e90352038c32485f500021f6c1b38aa3172e022466b81d5077e060c218862b01ce242c08f8687028e1f8a099c5a90bda2a8c66b862b021a18da098c38d07120f0c1e083bf053e1f3c36885ed01fa2a8c0208ca506ce2bec1b98ae90d0e18fc18181c70b01045e5528407014a00ec54e86d10bda03f45518b2900820c0416a8686821f2a7c5618b47154104364a58261122d03be5528345080e2a7c5618aa100ca03a43a387490352033c1be817b109e16a42cc80ef0ac6155c2ae85db0fb62a8c5cb8cf519ae0efc26f88ad0c6d03be55280730fb60e22074ca9f15862a8401d8a9d014a019453886950f6a2a6a06bcaa309ca102c4cf864908be1c0c3cb810e819f00ec54f8ac3154201940528a71019e2a6c54e8aa10f6a1a52067ca9f090e01945618aa114e2029401d8a9d143a1d2450d8747046a033c54d892f0c0a035c487891515462a84023874714361d2454f8575034e008455380690b1616a44768bdb0bda22ac02085810b922c3447e829f196a08244bf40d786ba1924552813f19ca0a7c1be8b2680cb2aac54f857501de03a455182dd155600a41f1845308aa2d342148421088a00ec54e81e5180233dc6558423083a0a2c54d892f1c3e3a4c5e680a5034e010c496898502f604f442c8aa51c1a15242f988ad156a080431c8c35048a252c6868a1702ba01fc06b82770cee19ba02dce0d19ee32ac211841d0516313c70f8a9d0e62185402d80651c4607a461b87b9106903be5558aa3179a0b740748a9f034e010c2ba80e3100a004404e813d169a10042a483af1871035e0148aab076a011c6eb8dc30c12012c69b8cf715461b4c4bc8beb0e62313c25885d7104a2a9c30e8e8105ba) (ReplayFast.packedGroup 6 0x22ba07bcaa709ca00a407b8b7b0f8a1eec219823f196e0a44344837d1a5618d454d416796f615ec080802903fa007c00d82830ac62e2455380f709ca329c2208689034a0be43fc84930bee21646058167023d07d667b81f485971b9c386420b9956082a162c2b909410aee5508a8f17350ae61d4802106e100960108024815b02b455540a7814e2aaa07fc0ff155501d603a8aaa826304c4555410d821a2aaa07ac0f5155500260048aaa855b00841c842a78bba2aaa152c02110090a8e6948aaa8537208c555428d8e722aaa142cced15550a0e2948aaa84f72bdc55542778b762aaa139c5f9155509c64008aaa84b731f45554257910a2aaa110c221155509562c58aaa828b051455542538d2e2aaa128c3b91555092e28e8aaa848b138c555424199422aaa11fc833155508c63f98aaa844f0d34555421d80422e2a109cb0d1555083e5438aaa8413290455541ff94d62aaa06ac02101a907be4758aaa83d722ac55541e58b462aaa0eec5c5155507662d38aaa83ab293455541d191462aaa0e6cb6f155507264a98aaa838f284455541bd945e2aaa0ddca07155506d644b8aaa8367229455541b1946a2aaa0d6ca55155506765298aaa83331d245554189912a2aaa0c2c88f155505264a28aaa823b28cc55540d394ce2aaa064ca6d155501965a88aaa80b71d1c55540259556012c550805b004a2a7c1ae8a31013a010a02dc03519ee32ac211841d15562f346e18dd705ba102c0258d37030a04745538e810312019406483f307f602743228b8b05161f444b0852f115e15040a484df01a605247068cab187e0f8467b8aab009634dc0f283ad0842010c1cd8e931c3e084c6858e2f0c3a25e422c8beb00b506265558185023a2a740258aa1153e192465185b5100a16dc22284530ac6343c552819b0179047608e8aaa830b0d7455541838e66184c60e85cf083a00a467b418195561d2444b865e82f72aa45188aa282df2d6c5548aa305ba139418b8035049a102c12482d912a200f46088ac7082222c421e855508ca019c26a805f12ee0624521415d96b62a8c16e84e5062e102c01a8a9d0492254406c8067034a10420a7c05f148501863c48c5f0e9631e4440846b1d2613a42548060815b387c55486c90f6a011c42d85210042387c3ab8aa716a22a8c4438aa905ba139418b80470d9204c43a481a9006a2a7c52b814f13ca033449987f9084e102c61380750c56232c35b895302da318c1d283f716b6329c32b84dd009218ac036807b0b5a02b41d18b1c829f00843ab8aa715522a7c52b87b50d9204c4538814f101a2b1417481a9049e2a8c27280cd0ada0c5c631840e82b30d8c6e14157930e17c438440a79c1a1ed403a86c919e20084650885b0ef605640ab8aa7128a28e42ee89d903360dd430f836d0bd62c0c5d380a682b32aa436487b510b6187455380cd096d055e706807d1d2617c405340ff8d9212443ad815902f9029e36487b5026201d44068e4110b61dec30d87330b9e1e9c65f8d370042181c28d817d153e34341c78c050c02256462786eb19ee32ac304848b021e167c4168cb902ee2ddc42283cd09420ea441c826d17020cd41b18dc280fb11b455140758d921ed442d877b0c362aa40988c2f0e66173c65f8d37004206a439f8b510e921d1c2d48cf709222a7c686838f180a05f41be85eb160618241278979189e146c35b8beb0dd21bac37086e7105a32ac240815d154e3a0c03a8887111e387c720864901fe383465c85d9137e2ddc5c0807d1552033425b407d88e20f3425083a9107209b403e81571d2501f64478e41110e387c54f86091a1a1e9c65f826d08d63a4c5b8829b0206388c61f8bed089d01d6551874702fa16a41be85eb160604c43648b5109221ed428d86e90dc21bac65587490dce120454f873f0c1234dc6868cf70916167c0ae8e83154e32fc260871f035205bc36487b510b6065c2ef81311a6e2a7c3048cf70b9e34344bc8beb197e0e3c62788370e6630144168491049e370c163874d0e1e370c0028cf70f4e2aa40108649014e03fc20784111c1a158c570807500da01a431782a30e963a4c47984af1c8201f20b7c74702fa16a42f58b0302621b245a884910f6a146c37486e10dd61d243738481153e1cfc3048d371a1a33dc245859f02ba3a0c55385cf12f22fac65f838f189e20dc3998c05105a06a442d877b0c360dd40bd8b6f130625a44c08e931d46370c163874d0e1e05bc2518e1e82f70e540988d37153e1cfc3048cf70d921ed42e78d0d12f22fac65f838f189e2aa42f5851b0dd6122c2cf88370e66301441681a902f625cc6318ca701dd05ee5a88395153e1cfc0d48aa91d4605ec2b18ca701dd05ee37f8021064a1efc70f8ba7104e05be37f8aa90042370c163874d137e12bc42283cd09420ea441c826d18f2388c053813b0b5d0576364877b14721ed442d894512ce065c42e813282b3133c35a86e10c1d052e2d28a9b0f6a27820a3c6e10e2904fe039829d0f4a03dc152413b8abe0a7467c87a482632aa4086c10d026204f454d86551546102c4978a9f15861b243da89e50be2028c05e861101122b343f78a51050a23cc0f7813b055e0a5435e413d95a62a8a098c13115a62a8a098caa7128a28e40cd806f0179043616e8aa2820b064c0cc816e819b1b244f280470f6a2a8c16b8b7f1942)))) (q (q (ReplayFast.packedGroup 6 0x4ce7408b81095e010e7498aa71d021874021412f8be21ed428d40419c3e375c65c80df0bb20102086c451031e08e2074c0e9153502be5a180ae820f139416e87de81fb383c55283c702ed03de65584c081d72a7c686886e817325e4075403f954a0d3c0b9402b807e00ac05c40eb97d61c4c69b823b1849039e54e824901d62c6a06bcb93038617a2025ca9d025e1b0a020cb770081010e422804280832114020404391320402020c89f020100861be8aa300162a9401083510a9e0d5438c804100260874554404180860d441be8aa312ae0d9c0738359155100860108aa8804700d4552807315461aac69f402180422a8c0118aa300162a9401089e50bda0df432787b50dae095454f815f0e1a07641278aa5068a2a8c16e8403006a01cc35c864900822a9c0a4827d0dd21e84370833b0fae1f7414f827080832a7401e80530171008e5698aa08043002c55289e50bda05a40ad8165154600ec54e80730d9603dc0108aa106d61ed41658ac4804308f43a9400b8042002c328802300960104550402395522a7c06b80230f6a17b451b4023954208f404f8bbd12d5002e551810d1c8200840cb81930e46062c30d803513a60e5467b8cbf08f2002c4f285ed06fa370c551864f16061ed436b8041153e343460e870d04aa2aa4011882b05ba2b4c20586491c3e30fc3208d3703b20ad41438927189e09f44bc875f0bae2fac1a2836108be15c4706813702ee041c38e87a7178e1bac37387a103ba06f46178cab01fa176c354885d1306229a086caa115a62aa2083ca9d025602ca061c07301862aaa080c2c5055a0f32053c0a7154901c60388aa081ef08d410240dd81ba2aaa07ac1f9154103960eb8aa880ef2a8403b8aaa81c7153c1158aaa81b315d43e58aaa81af0684134402f85da00ba062c35b038902be41f8772815707243064095805a205c555408d805a2f7c5554085818a1a4203dc08d088d01e6173869080d700b4697404380f22a82020ca9f034e1ed40108aa31552009427f85ed146d0086554804300d6008455189e50bda05a40ad81650c9e1ed436b8b0312861ac428d897d12e6262c0e78375008213bc0558bca80830b742058041153e15ec55185ed06fa0bfc6578301053e0a1c497893310d221e4403831111c62b4c544835d08be07640d18085049e1b9c58d406b80422a8c4f285ed06fa056c0b282e1038208d40df8a9f081601ec56980430c921ed458186b1033e07644c5806b012a068c22f82b111fe1d7a04ac021038205940ad823500f6010c4f28a9f0c921ed4358819f15462b4c0df81d900d6093c581898b0d6e15ec2f688e1012a00842bd89e502ca056c11a807b0aca010c58186b715462b4c0df81c10f6a07641278a9f0c92073420585ed06fa217448b81f3152e0a641b38aa7171202bc099409590c2249c06b809501461e840f74095804201ec5538b8902ca056c11a8aa315a606fc0e080430f6a076412781cd06fa02bc0cd845f0129035e5518d4906ea287c54e8003029a044c64d406b84fa07540ce81cd10aa1b04164829503ba2f1c0d882cd014601aa057c19b0a2203ec58d407b953e05940ad823505c22a8c0d38c3100490086554802100872a8455189e502d2056c569803b153a1b1c54f81a115422a8c11e8b9b15a6102c04f87ab133224bc1308b7c80432aa403d8a9f06fa0d74010804281571b8c54e407b8bda279436b87b504ea2dac6e18cbf006a33dc43f847902ca05a40ad8c1d10562a7c304851b1a1a193c55480231c3e192403d8dd7106202ac05181310b9e216c69b81d912f2177c30d8c4f0dd61b8437486e717d620942458bfd17b61cc42cf823516862e4c720826510362e0471184cd16e212cc1e684a1057220e42358e83171205244b340ab80f62aa42f686d70f6a146c3278aa3154e2e240a485db06c2061456981d9012a1ba40838aaa81472a8c54e80d908f902563da864f0dae2a8c55482dd081617b454e803d09de0c0403e82870ebd01f64f280e480f72a8c55482dd00f61ed432786d702d22a7c55480a303b22a8c4f2837d0c920b940ae83670d1230cc03e8c0f04b63a0c053407b954e2e240a482410bb5008e4f28169153e2aa43278757003e2a9c7418a591546057420584e5014e19240398345043e157c57a83c51319007e01a8aa90bda05141be856516f61fe425189330eae2a9c03d8aa3155205141be89330ff21d5c5538b7b0aca102c671801f153e267c04a8757154e2354554801f126617b4671864f06fa267c205824d0c92038c462870308be035c3cb86530cde0a240368022812b232c324870301ae117c3cb8ceb0d8a01b41d083ab16aa02ac1fc407b953e1ed436b89e514b2218455181ed10f2102c27280050fda0c0415085a50c560a4413d80af0d121daa011c07b138a025200fc5650046007c55386a116f61fe42518933021a0e9c07a8aa711a20dac22084431a9d03d607a8a9f00522a9c08081fd0bce0b744998b7b0aca059c553899f0816179c0c882dd09ca24cc5bd8565074e06a412b81a5055603dc148866912ae1c0c5d982f514f9059e6538cf90866318c0b3805b039207cc3da817d122d03d654f89c301ea08fc0d4843281eb2a9c0148a9f133e329c07a8710847f040401481fd05ba2a9c67c816702d906962b28b7b0ac61a4c4688aa282cf2a940b38aa709ca) (q (ReplayFast.packedGroup 6 0x7dc0078aa7153e001c5528185151a06a45a381f2801306140078aa70416091403786c903ee261c4c789750262183c08f859a800f01bc0f6803b153a1b240fb8b2f0352003c5538073000e02d42b180090af615ac0a48051017900260f6803b153a1b240fb8b2f0352001c0488a9f03fa2d1c0f9400781622aa455182d7082e03340a981ed00e601bc01d8a9d0d9207dc59787b5153e06a40078aa70012216c024801904ce18fc14f84f1011a158c106811d0462077c1368203117e268433980070b92248c0048655001e30f4553408d955213ac26f84f1053e0cac01d8a9d0d92003c5538149082e06a40f681f7165e01cc54f866304b20b3c1bb80fb14e602340ed81fb04020dbc11b850b0aee0edc0f3877e80932a8c20b81e306e6012407d83950ac609544c481fe819b2a8c0588a9f001e2a9c01c80cd052e08bc12e8280819b01bc3da803b153a1b2442d800f154e052420b81ed00e607dc5978a9f0352078c1b9804901f60e542b1825504b216140668025044d03361a281b68163066402d823500762a743da80b0807700ec554400f955200ec066400d801a003c0088a2b029e2a6a066c207153a04c4066818500de07dc54d8145017a01dc1538271046a085c3e942438ab6090a14eca9d0f4e33dc69b80f70df103360528aa8810b021401387650966131c06681008117022c2234207954a157c0398207154a0a7455142c992ae0f540d486aa858b06a40d0869480df01bc55442b99b861852158cd3719ee1a440f4859f1aa2340c3958c2f0e0d058e2728aa502c6350a0b4c01d00362a6c0b486d10bda08244b282ab938a1e8a05bcaa7055602dc1488688855b00ec55442a7955201bc00540f181e2110c24642a5908232e405d42a39686075a150c0bb02650a6e67b88b700f101b6012806c80eb009403a414f804a053c04c833d15450a66012814e838b00940e241bf804a06fa0cfc025033d06060128180803f009400f4295804a1592098c02502610a36012856880c3009403040c3804a030a119c02504650a06012828084b3009412c4045804a01120c3c025030d01de0128076818f00940634161804a058202bc02500ad037601280dc817f009405f8aaa801300940044289804a0f22142c0250d7d0a0e01288d680a30094028427d804a15fa13dc0250ead09e6012872884ef00945a94273804a0a9a138c025054509b6012829a84d30094146425d804a0a1212dc02504f5095e012827684ab00941394253804a096a128c02512b908860128220842b009410a4129804a04a2126c02504a5092e0128250815700940554245804a176a120c025049502560128094847f0094122423b804a0902118c025046108e60128b8484270094109420f804a083a104c025041107fe01281fe845700944ec41eb804a07aa10fc0250d15087601286a483cb00940f241d9804a07620eac02503a9074601281d0839300940e441c7804a071a10bc0251a5506d601281b4836700940d941ad804a06b20ccc025033108460128b7a831300940c44185804a0612106c02504b905260128148823b009408e420b804a2e22102c0250f99034e01280d2819300940644065804a01920fcc02516d22aaa0fbc02506d507be01287be80b7009402d41ed804a2e820eec83901762c8a0ebc70f01f902e667b8a9f1a1a182405c41d38dde1b945db41cf95361bec0fb8d44839b1cb438d8a9d049205320e1c6d30a1a173a0d3cc59109214e4080408d884a331421a4069995632fc67b808d18ce185403480ba82ff387c5528e0d184211620b7ca9d0e1205fc09387e882971f5440482cd06f209e421689d6823f1b8437486ba8163279454d86550be20414058411199ee0c84398807b116602ba07fc6d319ee25e43b98e1f03a61cc403d80af1aa2340c10b8b0881df009c06ac46b0c4225c408040cd890620e205dc74b0ea22a92012caa9153e0d7415280d508a600941cb8aa2804b2a7c0d38025154502b60758040811b082c54e4033881600cc05d406d93ca01d40c486c9038601b4110817a80db044467b87a7026234dc5548047197e2a7c36481c91546173c07581c301fe06a40b780f70df2370c682828b189e2ea42eb8b5b13ca2f14610813b1c1a062c54d88370f82370c1638b4315522a7c02386c90f6a2a8c205829905d207044f28c270d6e04bc38f8bc900da0334555406d9c82023409d8411081e38340368ae1182a318c07780ad174e047c54d847510b605647418c210e96170a07fc2e91546102c0a540759552011c098807501fd053e3da86c902622aa45518cc3025e1c7c375814f03b200040be41c586d628c20e1c7b51535070655184e5062d06fe5548047026234dc2e780eb19ee00d20decaa9008e1ed4364885b1c1a0dac72080c901a618744f2845108b22ddc4228101107209b45c089bf0c2a370a0d8c61d1d0200d46e186be834b2a840d08a651551067e2b28b7b0eae2a9c6318aa914b2200a07cc06d01f1067614c8062832f05443648b86811f3a0c553846b09d2023c080417782ee2f44231410f8f4e043a0c9ce1f142e26fa0c0cb890301062e30a817682e727e46e040f981f209245d784d882cf387c3b9859082cb0844106866682bb255c05d415b8bb22f440bb404d953a049c026414595361b24585820d0eb104de0448a9c81af375c3988e1f01ad) (ReplayFast.packedGroup 6 0x5c0bd855f15522a8c272804700aa027404c87971536029c0838e83090a0c6a00bcb5b15520ba40e0862b1546005c18c8063013a02643cb810680c72a8c554831507e9005e01a806315462aa4272840b0eaa29f4148864906cd00460028aa905d2004400b842708be1d7a049caa9068e024c4ab800515e5024e0028a9f0d922a6c3da8093000a101c54d87b515520ba41a280dc812701cc0d186ab04422bca048caa9153e00140488a9d15862a840238225154902465548a9f01222a940918047022e001454f8091154a024c10582e905d6048c0a4809700ca08ec4fe820506b61a24116409781222a94049814904160ba411d823281271bf4553409181222aa203cc0bb04f6383c03c4091800a0892044c1990cb501c66e1836280db2aa40238cbf02620a740a78a9a80d700541b182c70bbe2dac30d8b9318be0214047827b1c3d019e5548005154a2a8c0e2806c80b31b24097404d82f22a7a024c00501ce0a3c684404587c21b246564043806a33dc123828b189e005454f83c71c3e11643248cb90ee604cc55187e7171e2ac43c9402d953e192455382f9118e05c407d826d00d61f5a014c00513fa1dc44b14019953e2a9c0148a9d01f2013200ace41000b2a8c54f8005154200b411e8aa9009206840228071002a024c033876b09ca010c12f80190816194a024c045003200540028aa10136025c55b4045800a2a8404f8a9f000a2a8400c801501ca2a745548441000208f40d28a9b0be224bc0d087ab044609844f281af12d6048459687df15460a440244019800a2a84554809f0032214454f8005154200b411e809f002a06843d580670ed6079c1f58560802b00544848aa9008a2a7c00a80051542068411e80910f5609840d28089153a01645538a9b0be224bc0fc8aa504161a04553820b13ca052434e4091800a027c5504089953e00145508aa90342027c3114059953e00145508aa9047a06845ff809f045100565548059002a02940448005153e2a840d0823d013e1eac1308ac317362ffc21389e50c61016654f8059154a001455081a1013e0054052808915460b740c2890d08322e6c0a1801308be0ff2044c92f1535016602c8aa880d70a7c1344059802a011654f800515362a840d0823d1586027c1ef81950f562a7413081f080672a7c1b989c517c500564808aa91546102c551800500b22a7c0028a9b00662a9402285f116c22a840d0823d002a001404f8aa0802b1eac1308015153e001455081a1047a1eac130812907be059409b4015954e01bc54f8011002a001454d85f115462d840198aa505c22a840358797165600ec148808902ca04a460a811a808b2a7c55081a1135900ce54f80051542068411e8aa90066098404f87aa80672a7c0028aa1153608f440f8aa30066196450480f5148e2d0454e403385c201145b0803280930c6c2e84033953e2a8c0028a9b154201cc4f381a1047a17c44e8896b00fe027c1ef8b9b002600cc1a987350f562a745ff84c9097e0aec18f85e304d60a3c4fa87fb0a2e1d52022ca9f008a3a4c0588aa5000a2a847078091154e18745548e81078e055454f8005153617c45518aa1005a370c2588d3919ee30fc6a0841d183a313c2eb8d0d034208f464780eb1972062c05c87ab04c2291c54f8005187e2a6c6e1881f154200b43048cf71a722a740438b410b3e08d450482c7186e0c1402440b9813e2a82022c0b9153e02c45528005154208f40488aa71552011407a89bd0c8d02e654f8005155202c45528091154e2a8402281a1047a02f40028aa9154602c4552841715420244553804504c202e44f28a9b0be202445538b611682168411a898f02ca09f205cca9d19ba02e205ec7ab137a191a05cca47154902c654f800515422aa40d089ad153e001455480b1153e27940028a9b0be2024455081a1047a02e454f8aa7000a2a8454d85f102522d840d0823d04de08d40b28261013e1eaa05cc5a104c2027c3d540b198ea2a72048ca9f000a2aa454d8aa3103e2d841708aa1034208f4595803b0fbe111422184410c8e03d43d5826104be17c44f28b410b4208d450486b70816059448b8243119e194c0f9408d8136098a037ca9f1542068432482ba80b32a7c55081a1013e2e6c205899880a3383c0f4875d01dd012e1a2818708bd012670f8e230511010e20f8242807708f40254019847a06ac0a082288027004c00b81ab0575003e32b83d501a60cea003c0f1154d00160028aa5000e07dc0078129154d001601d806f0032001c0fb8a9b02321ed420382ad153a1a5404f857d138a001405e403b814a2aa200cc035153e00640528aa8803300643da8a9a803300645a381fd030a2a9403981d103662474003800f154e07dc3c5849b0342024405a856301b207ca00cc00f154e001c0fb8043007600643da8a9a808704a4552403b814a2aa200cc00f154e001c0fb8a9f0292086c03988b5018602d41628a9c800f001c54d400984ca063c0b3400780de003c01d8a9d000e2a940248cbf06ca07b467b8479183a2a7c3048d0d1956108c68f8979093212d46e185d71c1a130405c861502b63a0414e82c7054a12bc1b18d37185e00640fe87a7187e01444e481e100b20024021405180de001405e4049800e2a9401d813115390066037803b153a1b243da80190d6e27945bf4009801e2a9c0a480088033))) (q (q (ReplayFast.packedGroup 6 0x4454d8aa10f6a002404a8a9d006e00345538013000a2aa400b800900aa2a6c03b8aa103da17ec13b4017844a2a92009c629154a05240094009802a00140488cbf005234140088aa11a6e2aa466d800d1d022a9c67b828b1752313c004809d187e005c6568c67064220b400e8aa51c1a009c0048017153a2aa41748505089a14c2013ce930c3a09ec70f8d0d05063704073845f13f9007600282251551006e00a8aa700f6307c36e813300f21dca00bc0051536002455087b515521b2411f80170de61bdc1128aa9001a2a9c552820b19522eda00bca9f002a34dc0148091197e341467b828b189e00440758609187e343400d801d139230bc49a859f106e2ea44168c8919b600347408aa719560f6404582a316ee009c54f80151a6e00a40488cbf1a0a33dc1458c4f00222a6c00480eb0c1230fc686801b003a272461789350b3e20dc6448ba9105a336c65583d90546022c55087b504b62b6455482e9001a01cc594802b005e00440048ad915362a843da825b00562ca455482e90f2a005a017c773084e180c09940279c1a07a405d8b8101aa009c0f08dc2801300140048af3154900260028af31a6e00a40488cbf1a0a33dc1458c4f175200446448e0d001200c4655810f105a00bc14e8837197205dc00a800d0266056405d402f884e2aa417480110a0a0af406d804f0182102c5514009801a2a9c0a4800d154e2aa454e8ca90492004401b820b001208440f788c30585002661f8d370052024465f8d0519ee0a2c6278ba901d620b468680111c1a006c00e89c91912336c0e586f9106e32e40bb8c2f153e0054002800d1d022ddc5548011153a00bc656860919ee006c00e89c91912336c5538091197e0f640f48009170204cc06a8a03004e117c0b981e080632aa40088aa3081611ba014c0910b9d0046008803480272a840f6800d154e2a6c2fd85b304a1004600a800d00262a9470680111a6e3a040488cbf19ee11e443f8c1d189e12d46e185d7006203ac30a802902b62dda014c0150022004c552800d154e01640488a9b1b8634dc65f8cf708f2307462780291d26018c70f8e0d1d0218540c980bb018e0e9c66c836303221c8c37c8c3f039500c604885ce80532a7c00280111a6e024465f8cf708f2004c5528c1d189e2a8454d8cc313ca0034553814900c601642138e1f0052082c7068aa90f6a0af42bc8031048a0d840c481b513f20ec40be891d187e370403f82b50ce203ac6108c6880c702440088aa11536004c552806300b2387c048801115422a6c2f88cbf19ee21fc23c80131c1a2aa43da8d3700ce307462784b500d203ac416817f08b2176450b861501e637040e681510a35018e031800a80d3004c5528aa90022070c5504067812232fc23c80111a6e2a7465580f70f4e173c08784131752313c4168e1f1c1a176430a8dc280c700540068aa704162aa454d8091026605240188cc3041e091202cc013154a0044550800d04f62a9a018ca9f001a2a9c324814904160ba454d80910f6a14144ba8987131e17c438485a117fe2a7465488090faa13c41ee8b1900622e3a014c00d154e05240068aa700262a940088aa104f6005401480111a6e33dc0488cbf08f230fc15a828b189e2ea40068aa700262a941058e0d1536387c30e80631d26019c68680eb00b220b40cd869f185e1c8c35680250361019e0028aa9084e0274174845f0ebd018e5548029013a00445508a9b01221ed42f8806308be0014554842705d21d7a031ca9f01f6280c0848a9d0db208fc370851a805300345538013154a082c55482e900222a840148e1f00c6019411d8205000a34dc67b8091197e11e461f82b50516313c5d48aa913fa03ac4168d0d013a117c5528055001a2a9c1058e0d15422a6c740861d13ca016403380690bfa1f6418e4069804a029a033c0250379018e00a80291c3e004469b8cf7012232fc23c8c3f056a0a2c6278ba9001a2a9c0098aa5041638345548aa1153603ac4168063002202445508a9b0f6a019c364823f0dd217c428d4067955213c4014800d154e004c552820b00222a8454d80910f6a2a74654880900ce3a4c1f28505089a17c44bd88ef0e11019e61f8091197e004469b8cf7056a03ac6868015187e024465f8cad18ce004469b8cf708f20a2c6278ba9105a387c0098e0d001a3a04553861d0506370a031c63b0fae02fc6e18ca90c2a2a742ec87a700d201d44b7813280b32a7c00a8cf7012232fc23c828b189e2ea44168aa9001a3a0454e8cad01ce280c6338dc11d260a12014c00d154e004c552801104f62a8200bc015012232fc67b887f08f2307469b8c4f096a2a840068aa704f6383c54e8cab053a043c15c8071105a03f41504013800a08945544011800a2a8c5698aa8801b2a7c0028aa905d2003455080130342027c5cd814307e100365548011153a005c54f8011153a0244554800d0c921e5c0144017954a00fc00b8957088604ac4b14017800a2bca008c035000a00540488cbf1552024c552813d0b9e341469b8e0d15361ed4364885b19ee0a2c5d48c4f002e07240c480111c3e01b40758159105a32e4711815b00b202ec38b8b810c3613345b887b5034e023c749820b048a263c0ab4011953e024c55280170392062414a8c6315362aa4008806715b2255c0ce404783ba040200bc00501262a940128a9f13ca) (ReplayFast.packedGroup 6 0x41400e88e50f4e0f1c03986491c3e009c1278a7f000e280c0d186ab094e32ac7408a8314b60284255882518e62ddc0128dc2804f004c0028a9b0f6a006c364823f146100960048003002a003470f8731015e2e0406a86f901ad00760028013001a000c0048015153e00d400d86c915362b4c3da8c2f187e350420e84050be20f1c69b8e1f05ba002c4f28105002e313c3ff801d1a1a009c1278249111232ac62e81a901d620946398dc301fe00940994027806a2a7c0068003002a002461783c700e6192470f8a7f03461aac2538a8314b604d4075882518e604cc05787311b850096567813a803b2a7c00280130012003461f8d41083a101454d87b500361b2456980171a6e313c3ff800b0be21924000828f0412093c00e8d0d1b86009c5fe8cab18ba00940758864804b00140098009153e00d400a8c2f15a6102c54d8c3f00e634dc0be82c51b8633f407f813b0265007600989e50d921ad40a382408037102c03982dd153a039c124803d02ba0a3c4a8400b80162a9400d8aa305ba039c54e840711ce13d402489508037004c00d8a9b0f6a17c4007800b00ca163400e8933052a2964551802103ca03a40e480250409007600d801d154500960028aa5068a1d7c1cf8a92803b0044002800d006a0054001800b154a0d1406783c71c3e30fc6a0841d080a323c1458d0d12f212643ff8cbf1c1e057c35c8d371d0203ac0218cb9053a1a44146401b800a2a7c0098015001a002461f8d41083a101454d87b50be2003c0058e0f154a2b0c69b8aa305ba27940828017189e1ffc0128a9f001a002400289e500162a9416e82f7185e2b0c69b8c3f15360a546e181631a1a2ff4553801d01d6009c655801b0a0e00a2012ce1f0d720f1c1a281c50b3a11643af825b047e0a1c48b82c10c8200945b581330ee631945fe8dc28053239417c84d68037004c0048011001a2a9c00d82530272167a013ca9f006a0b74039840704922d5c4738052803b317409a8c9d04a61c8a00bc00d1a82107460e400f953600d40028013001a1b246568423083a002c5528a9d009a1e1469b8e0f068a30fc0678045001e00d4001801300162a941a286c9153a013455381490be21e045a584070192034c4998c810ff20a5452c805d010602a42268996801f03ac021400b954600145698d370016060c627400b8022001400680030026005400480351a6e0b74686843900ca0fbc265800b1c1a0bdc007809d00aa2a6c61f85f10f6a096c00b8e1f078e0d143af82870582245c00e8a9d19561e9c30082a9185e03ac6398825004a27940828029004e04cc6e180fe8053001454f8013002a003400480351c3e01cc6a78689094e303c52d81331b861c1c25581110ee5009e1a2807308161e5c4c683990d8900960028035153e004c1a28073081615e447282b71a9e129c1558032802f004c00b80650471003e0e280128017004c0e2800d002200540028013153e00d416e800f05ee34dc686843907de132c00e8a9d19560aa40758cb915361ed42f8815b0d92102c00b809d00aa08fc012801300aa007454e8a9b0d9207ac005802a804b09ec3b9834502661d7c27288d90abe0a1c0148039027d003e009800d0022001469b8d0d08720fbc265801d153a32ac15480eb15361b2416e802700aa07ac0078361038e00b401281ba805b1d7c00580130f6a17c402a82870c82027404c86c9002e3a4c10c89e5165a2364017400f8022004c00680150012007454e8d371a1a10e41f784cb19560aa40758a9b0d92009c02a81eb187e027404c8c2f002e019406480d300563a4c13d822b03aa1fac01788d9197e05846e1400b802611343da85f1038e0274364840b002e0194064824d001e083c005873b005a084c14f80c4805f004c00a800304f63a0402b402b8026015400b801d153a2a6c36481eb00261b243da823f0be2019406489e5029208ac007898f184e1c5439d811e804f0714009401d953e0014009803d09de005c65482dd0816082c06480d3029219240e2809d00aa2a6c2f887b50056004c00b8a9b0f6a17c40e280551952092403280c902d600743648026805700ac54f801315361ed42f880550c92019406486c90532009a015c0e708be344c143805d00522ffc0cb83dd101100a6009800300fa0c02013c1eb001e084a00bc005153e2a9c00b899f0e222a8a00bca9f001a00d40048013002a005c6558423083a30746868a9d004e34dc62787a7055203ac63982470d9219247418aa70192034c65f80f7053a307c04581d716ee2794551840b038a0b74272809d00aa2a6c61f8797185e1ed43bd885b021a00a4006801100122a7c01a8c1f154e0a6c4218e0d0cca157c05b8a5a805302ec5c0808f128e000c004801315361ed42f882110ff20a5449984a31b8601f403582af1c19009e0988012802f2a9c00b801d953e19244cf895b024e214438185f702ea049200bca9f0c922a9c0518a9f0026192414c8a9a802700145508aa915a62a8a008c609153d003667b80348013375c001c031000a00540488cbf002600a443e8aa90012089455289fd071e34dc62784b506b601bc0068aa713ca09ec70f80c901a6004454d87b51c1a000c7408a9d006a0a7436481bf08a220b465c81590519004e0028aa913fa00440068aa7011a012a004c005155200440068aa70012023402589fc8013)) (q (ReplayFast.packedGroup 6 0xc000801304f6005c55140039552000c553801d1545000e0008013154e000c5548aa3026200ea001caa9153600340018001002a00d4004800513ca0a543fc8e83000e383469b8cbf08f20044123800f0516313c65c815b16ee002c3b38211154e24cc2f88a59094621845518dc314ba1b3c2058731116207a401e8061053a2e4a008c00d006a00540018009002600040028cbf08f2003c0038e0d1a6e3a0c5538395153630fc49985f10f6a34340c18247189e32e4617815b0f922ddc60f82a517022a8c3fc89e5032e21846e18bc9136201aa002c005153e2a8c553899f0e21003e0098001153e2a9c3248011133e006400680010006004c69b80eb0036002c54d8c3f126617c43da800f011230bc09a87f9052a279400f8c5318a221840828217057e2eca00cca9d1456139c0938a9b0882067c00c401b801a34dc0758cab055100460068d370b9e03aa007cc8f06ae2a9a003caa9001e001c551400f954e157c0398407001e2a7c00284070c921732007c099013a255c42884f50f2e21d414983a1072500060028aa900022a944d58aa280032aa4008800f0036004c54f8a9b126617c43648857153a000450189568037004c00886c9001a004c01a8a9f1c1e027c69b8c3f1a8210740088045048e2a941e38e1f08b2003c554828b189e2a740268a0312ae03ac00d400f80222aa40078013002a000c0068dc315463a4c04f8d37187e350420e8011008a0a2c62782471c1e008c0098aa915460b740088aa5080e00840cc80250026004455486c901cd00964ab8001051e23b424440238d722a9c740861d01590086009829500222aa455280ab01c600844ab800701ce052413c88ec80432a9403983408023004c54d87b51552002c008401b802a2aa47078aa519721dcc09988e51545004600d8aa715362aa400880171545006e01a801304422a94039803f059100460098a9f006a24cc1ea81a900aa027c0ec8221013a2a9403984070582006c010827f0ac6047410680b50fd600440c6824b09ea0452008c0150012004c008800d185e17c461f8d41083a101460e809f1a6e313c3ff8d0d013a383c5548a9d1956009465c8dc3004603f43988e8116ee01445c989e5020a167c52d87068043004c1ea805b033206a402a809f03b2088455180350026000c02a89330be2190400d8aa500e62aa401080e70d561e844f287f90292041402e881110c206e41ba402180262a7c55482dd00aa24cc2f88667013a027c5528073080e255c27a8d3f00020a3c740836d172e008454f803500e6101c01e8b570cf2020417d4021953a009c0b48e93089a0acc010826b0c56042c24f816c804f00340048013006a000c0088015003624cc61f8d41083a101460e809f1a6e313c3ff8d0d00aa383c5548a9d195600943d08cb9039e370c07e873116ee0ac44228046804b00440068a9f1a1a32ac1f0897901d61c4c69b8ac3010d006e0d687bc802f2a7c0028013006a005c552801d154e082c5698649001605240128a9d049213bc01e8ca9004e004c0128a9d007a13bc124801d154e052400b8aa5001606044f2801b12f625d410e821f00b60624107891d153617bc3da816e804f202407d83dd02a205343db805f00022a6c3da812f0b1a0824397814a804b00140088013001a005400b8aa5003a2a9c0058d0d08722b4c0c18d37189e1ffc0a489e504163a0400d8e0d0f4e1b240cd8a9b187e17c43da8105185e1c8c09a80eb1972056c5bb8025000a00240068003002a38345698d37026a03ac65c8e1f1952370c65580df09562e0437c85e901a90096109897b12ea1c5410f8cb10312082200ec005153e004c01a800d0022005400d80171c1a2a945698d370c92387c0cb84a90876007417c805f197e2a7465580f708f21e9c2e7810f082607d41238cb902b62a6c2f887b5185e00944f38cef04ea040c55c8a5b187e0a7468689bf0cca0f645c084cd0109009600d843709ca0b743ef401d800a0d2a00dca9f000a003400d8aa71d063a4c00b8e0d154a2b4c69b86491b86028c00e8a9f000a006c553864905b2017c1a5401d9956108c154841d0516091c62780eb0006002400a8e1f19720104398815b01be3a847518b77170226d425c884b034d006e54f801313ca005c55286490816002c0c0820b0292007400d8bff0daa1b5c364819702a224741078a9d01f62b6c3fa87d903de13bc01e88090fd2095c0598973072a08cc070401b800a00440068013003a005c686843915a6060c69b8c4f0ffe27947498a9b0be2009c54f800500220054001800d1536007400b8d0d08722b4c0c18d37189e1ffc30e8e931c1a19246e18029153e00140098113002e2a94654803d09de17c40a4820b001606044f28ad30c920b74139801b035200ac000818900be07bc012821312e6074c38a402b8be22794005820906da1bac37986f706fa1c545db86b719d603b2014ccad01463a0402086d301d5009e54e8cab020a0aa461780eb1b8600240018011000a003400a8aa51c1a32e40ad8cab15a634dc70f8731127a2e0426681a70bd2167c61f870718a6314457680d10cfa2dac6108bb4804b2a7c01e82490816290c3b680ca803b004c3da8a9a8037004c24d82150259005e002800d00262a7c01a8009002a000c61f8d41083a101454d87b500362b4c61780171a6e313c3ff89e50be2) (ReplayFast.packedGroup 0 0x1552))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000009000004080001000000004000000088000000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000009000004080001000000004000000088000000020000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000009000004080001000000004000000088000000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 87, 91, 122, 156, 175, 182, 204, 207, 231, 234] 0x48000009000004080001000000004000000088000000020000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

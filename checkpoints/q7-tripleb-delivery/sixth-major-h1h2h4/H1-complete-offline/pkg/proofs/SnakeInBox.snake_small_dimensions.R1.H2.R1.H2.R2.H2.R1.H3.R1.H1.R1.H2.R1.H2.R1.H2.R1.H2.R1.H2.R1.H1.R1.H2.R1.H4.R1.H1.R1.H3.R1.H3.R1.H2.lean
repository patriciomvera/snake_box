import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x128820)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x149e8c288)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x116e2626c)) (leaf 0x1da344668cb)) (.fork (leaf 0xf61cc3585b) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xffdf83ee)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x168eca592)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1346614c0)) (leaf 0x1f23646b859)) (.fork (leaf 0x17627c4e89b) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xf25dd256)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1498e2)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x125e44274)) (leaf 0x1ea3646a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1338b6)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x154878)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13f677282)) (leaf 0x1ce394718a3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 22 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 18 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xeadce252)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14fe9828c)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e635270)) (leaf 0x1ae35469893)) (.fork (leaf 0x1922a444809) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x105e04262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1736df2a0)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x13a66d280)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17a2844e895) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12e8ac)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1616bb296)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12d653278)) (leaf 0x1ee3646b897)) (.fork (leaf 0x1aa2744c895) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x110e1a432)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x18c7112ae)) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x144e82502)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15629451883) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 50 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 42 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xe75c738c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14ce9228a)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x11a62d26e)) (leaf 0x1a233464851)) (.fork (leaf 0x14624c41803) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14f86e)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1376674cc)) (leaf 0x1b634c6585b)) (.fork (leaf 0x17627c4d893) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12d82a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x15deb4566)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12e25449883) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x10e615266)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x185703604)) (leaf 0xf61ac2d84b))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x141e7c4f6)) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844f89d) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xee5d53a8)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10960b414)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x152874)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x141852)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4d897) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xfcdf23e2)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x164ec2582)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x113e2043e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x2bf)) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1448d8)) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 17 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(start h 7 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe65c5388)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14be9028a)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x101dfc260)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14e8ec)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13666527e)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1762744d88b) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xf45e1258)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x15b6af292)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13b846)) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a224447889) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10d613266)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15587a)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x140e7a284)) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 15 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 23 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xecdd2254)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1478de)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x139842)) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x107607262)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x176ee62a2)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13b66f280)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xfbdf025c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1626bd578)) (leaf 0x2023fc6f8bf))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16e27c4c897) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x111e1c436)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x2b7)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x145e84506)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c62cc51883) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 50 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(start h 3 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1298a2)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14685c)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x11c63126e)) (leaf 0x1a233448851)) (.fork (leaf 0x15224444809) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x103e003fe)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1706d929e)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x1386694d0)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1b62ec4d893) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf85e925a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13c8c8)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10fe18268)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x188f0a2ac)) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x142e7e4fa)) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744c821) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xf05d9256)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x156ea6290)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a8c4)) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10a60d418)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x153876)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x13de744e6)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1be2fc5089f) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xfedf63ea)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x165ec4586)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13365f4bc)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1422644b889) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x148e8a288)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 22 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe5dc4250)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14585a)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11762744c)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x130830)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1696cb594)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x134e624c2)) (leaf 0x1b23544c859)) (.fork (leaf 0x1762744d893) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x12c8a8)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15a6ad292)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x126e46274)) (leaf 0x1ea35462895)) (.fork (leaf 0x14224447889) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10ce12266)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1816fb2a8)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x142854)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 29 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 26 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x12a824)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x150e9a28c)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11f637270)) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623445883) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x106605262)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x151872)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13ae6e280)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xfb5ef25c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x161ebc576)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x13d84a)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1aa2744a815) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11161b434)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x2b3)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x145683504)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1c629451883) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 50 6 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(start h 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe7dc838e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x14d69328a)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11b62f26e)) (leaf 0x1e234466891)) (.fork (leaf 0x18628c41803) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1035ff3fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x16f6d729e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x137e684ce)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xf75e725a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16625c49883) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x134838)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1568fc)) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0x101153) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e899) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(bitC h 40 0 0 (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x12b826)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1488e0)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12363f272)) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744888d) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x109e0c416)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x17a6ed2a4)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x13d673282)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1be2844f897) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xfe5f525e)) (leaf 0x1762cc51833)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1656c3584)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x132e5e27c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x114e2226a)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc33837) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0xf61742d81b) (leaf 0x148689288)) (leaf 0x1e23a473869)) (.fork (leaf 0x15e2a4538a3) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [93, 81, 25] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe6dc638a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x14c69128a)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13783e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x14622c41803) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1025fd3f8)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x16c6d129c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x136e664ca)) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xf55e3258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x15d6b3294)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x128649276)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16228448889) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10de14266)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x184f022aa)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x14167b4f4)) (leaf 0x1ca38c62865)) (.fork (leaf 0x14227c4e891) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 15 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 23 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 19 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 26 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0xeddd4254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15369f28e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12163b272)) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744688b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x108e0a264)) (leaf 0x17a2ec4e83d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1776e72a2)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13be70280)) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xfc5f13e0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14c8e8)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x11361f26a)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x2bb)) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0xc21642a819) (leaf 0x146685508)) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xe9dcc252)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14f69728c)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1388c0)) (leaf 0x1ae354698c3)) (.fork (leaf 0x15226444809) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1318b2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1508f0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1408d0)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1422744d895) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xf95eb25a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14b8e6)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12c651278)) (leaf 0x1be3646b897)) (.fork (leaf 0x16a2744a893) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x110619430)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1578fe)) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x144681286)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e891) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 42 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf15db256)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x157ea8290)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x125643274)) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10ae0e41a)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x17def42a6)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13ee76282)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xff5f73ec)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1686c929a)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x133e604be)) (leaf 0x1c23646b859)) (.fork (leaf 0x1422644a889) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13683c)) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x14968b288)) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 18 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 22 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1288a0)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x149e8c516)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11762726c)) (leaf 0x1a23346588d)) (.fork (leaf 0x102a03) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1005f93f0)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1696cb29a)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x134e6227c)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1b627c4e89b) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12c828)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x159eac292)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x126645274)) (leaf 0x1b23544a855)) (.fork (leaf 0x15e27c4780f) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10c611266)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1548f8)) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x13f6774ec)) (leaf 0x1e6394718c3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 22 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x15069928c)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11ee36270)) (leaf 0x1ae35469853)) (.fork (leaf 0x11e23445883) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x105e04406)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x173ee02a0)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a66d4d8)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xfadee25c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x161ebc296)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x12de54278)) (leaf 0x1be35c63897)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11161b268)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x18ff1862e)) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1aa15422815) (leaf 0x145683286)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16629451883) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 42 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe7dc8250)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x14ce92522)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11ae2e26e)) (leaf 0x1c234466851)) (.fork (leaf 0x18624c41803) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1035ff260)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f8ee)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x137e6827e)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b627c4d893) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12d8aa)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x15e6b5294)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x129e4c276)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16625449883) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e615428)) (leaf 0x19a31461845)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15687c)) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x14267d284)) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e821) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xeedd63aa)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x148860)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x122e3e272)) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744888d) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x109e0c264)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1528f4)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1418d2)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e2844f897) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12f82e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1656c3298)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e84c)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x11462126a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x63e)) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x147e88288)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(finish h)⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 43 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe6dc6250)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14be9051e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x118e2a26c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x12622c41803) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1025fd260)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x16bed029c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x136e6627e)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1b62744d88b) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xf4de2258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14a8e4)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13b8c6)) (leaf 0x1ea3544a855)) (.fork (leaf 0x14224446889) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10d613424)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1558fa)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x14167b284)) (leaf 0x1ea39471865)) (.fork (leaf 0x14227c4e899) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 15 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xed5d3254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619431823) (leaf 0x152e9e28e)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1398c2)) (leaf 0x1b635469853)) (.fork (leaf 0x19a2444688b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1328b4)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x176ee65ca)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13b66f4dc)) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xfbdf03de)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14c868)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x12fe5827a)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13583a)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x2b9)) (leaf 0x17e2bc4f88f))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x146685286)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xe95cb252)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1468dc)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x138840)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19224444809) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x131832)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x150870)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x140850)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xf8dea25a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14b866)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x12be50278)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x110619268)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15787e)) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x1aa15429815) (leaf 0x143856)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 62, 94] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xf0dda256)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1576a7290)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124e42274)) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1538f6)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x13e675282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e26c4b88f) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xff5f725e)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14d8ea)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x133e6027c)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1722644b889) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x115623444)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x148e8a512)) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe65c5250)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14b68f28a)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x117e2826c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1308b0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14e86c)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13f8ce)) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b62744d893) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xf3de0258)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15aeae292)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x126e4648a)) (leaf 0x1ea35462855)) (.fork (leaf 0x16224447889) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10ce12422)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x181efc2a8)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1428d4)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 44 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 33 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x12a8a4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14785e)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11fe38270)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x106e06262)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1518f2)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13ae6e4da)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xfb5ef3dc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1626bd296)) (leaf 0x2023fc7b8bf))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x13d8ca)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae2644b893) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x111e1c268)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2b5)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x145e84286)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16629c51883) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 50 7 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 2 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x129822)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x14d693524)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11be3026e)) (leaf 0x1e234466851)) (.fork (leaf 0x13224444809) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x16fed829e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x13866927e)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xf7de825a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15eeb6294)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13c848)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a62cc49883) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1348b8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1887092ac)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x142e7e284)) (leaf 0x1de39c71867)) (.fork (leaf 0x1c22844e899) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 38 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x12b8a6)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1566a5290)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a844)) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10a60d264)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x17aeee2a4)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x13de74282)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1be2844f88f) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xfedf625e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x165ec4298)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13365f27c)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x114e22442)) (leaf 0x1d236464889)) (.fork (leaf 0x1021e42c839) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x148689510)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2bc548a7) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 43 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xe75c7250)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14c691520)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1378be)) (leaf 0x1c2344668c9)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x102dfe260)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x16ced229c)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x13766727e)) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1762744d81b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xf5de4258)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x15deb4294)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x128e4a276)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10de14426)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1857032aa)) (leaf 0xde1ac2784b))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x141e7c284)) (leaf 0x1ca38c52865)) (.fork (leaf 0x1822844f89d) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 15 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xee5d5254)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x121e3c272)) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10960b264)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1776e75cc)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13be704de)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xfcdf225c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x164ec2298)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x130e5a27a)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x113e2026a)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2bd)) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x144858)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 6 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xea5cd252)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14f69752c)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11de34270)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19226444809) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x105603262)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x172ede2a0)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x139e6c280)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x17a2744d895) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x12e82c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x160eba296)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12ce52278)) (leaf 0x1b235c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x110e1a268)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x18bf102ae)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x144e82286)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227448821) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 45 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 39 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 42 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xf1ddc256)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149862)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x125643484)) (leaf 0x1ea3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x133836)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x17e6f52a6)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x13ee764ea)) (leaf 0x1ce394718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xffdf825e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x168eca29a)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x13466127c)) (leaf 0x1b235c64859)) (.fork (leaf 0x1b22644a889) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1368bc)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x14968b514)) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2bc53827) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 18 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 22 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ae33a84a5192931d663a867e99530b741694ca788de1262652c4b90929328e33d846f0ca611f2650c53b17e1327e33e8c9d0d9a06aa64ec1af0cf9326e03983770cf532661678684992f133c2834c958cea16941c683a4969b08fc1228b4d04c62fca649c56717b215b2648c0cf04a9323e2708566991b15bc385856c9917194428f85669913171c2e48bf0990f0ea433a4c858b6216cc3484c8385e2197c33d4c7f8aea31fa640c1cf03a22fba63acc750aa231fe2bc8bf498fb0eb433a4c7b8cf60bbc038813498f30fec2e483ea98ef112c37d844498eb19fc2a68bdf0aa131ce0e681cb17dd31c6155828e98df083c1098c6d8a361662635cae315e5306660c893498d330644994c67983224c2632cc19125d318e60c892c984b30944274c61984a213262fcc2510953176612884898b730944234c1f983e210262ccc1f107d315e60f883c98ab307c41d4c53983e20e2611cc23104531466118820989f308c40f4c4d98462072625cc231035312661087be988f30843de4c4598421eea621cc210f713106616879c984f309c3c64c3f984e1e2a614cc290efd3076614877c98671dbc6198c1d0ec130f6619875c98770a8c155868107f2112261cc4d70bda13e261bc0990ced2e4e4a484e3129530664948bfd12552c6e33b80951636026a609c7950f2e30561b2806d0cfd308e40b8bfb1031307e41a883718370ffc200867b01a21a0260bc8250d62209a612c84318062112618c7eb011e1fb261acc350ffa1fac3f68c2b186a30bc61087fd18621ebc3df87d1186a1ffc3ec87e498571f0c35587c498631fb43f587a50d521e9a61acc35186230843e08c2f0f6630ac3d18c270f26309460b8c1b183e308c60a8c1315e22bbc3914c1398261cc260acc150e7d308e6118748983f307c3ab4c1b98361d9a60bcc170eed30966128784986330846178c2d184e30a43ea87d70f861f143df87af0f621e943d3879f0f1a1dfc6188c1d18321d7c3b0875b0e9e2e4c3a64c318ede1da43b58091186130d63ec87e8986730cc3a58bf70e9930ce60c874e98630eec33b4c218f6a30043db4c2f985a30ac3d04c2d985a30bc6108c1d18321dc43b9876b0ebe1d843ad874f17221d32617cc290f0130b6613878e985730ac6148c250f0530ae613879098531de45ff877a984f1e1c5fc8788984b305c6108774982f306c60b87649837307c60d8754983f308c60f87469847308c6128aef15da1c82612cc130e5d308e60a873c9843305c60e8762982f306c60b87529837307c60d8744983f307c6108aed15d61c7a610cc130e59307e60a873a983b305c60c8750982f306c60b87429837306c60e8aeb15d21c7260ecc130e55306e60a87389833305c3a08c1918362b9c57287189837304c3934c19982a1cd260bcc1718322ba4573871a9833304c3944c178e6e30563388732982719b43924c1180121b940054c0f80121b8c0054c0d80121b840054c0b80121b7c0054c0980121b5c0054c0780121b240054c05800a1a840034c03800a1a7c0034c01800a1a740034bff800a1a6c0034bfd80021a640014bfb80021a5c0014bf980021a540014bf780021a4c0014bf58ce619bc3464bf38ce219b43454bf18cde19cc3444bef8cda19c43434bed8cd2002a5f5c66700152fa6332800a97cf13dc0034be589ea001a5f1c4f3000d2f86278800697bf13bc0034bdd89da001a5edc4eb000d2f66274800697af139c0034bd589ca001a5e9c4cb00052f462648002979f131c0014bcd898a000a5e5c4c300052f262078006978f10340034bc58816001a5e1c409000d2f062038006977f10140034bbd8806001a5ddc3e900052ee61f38002976f0f940014bb587c6000a5d9c3e100052ec61bf8006975f0df40034bad86f6001a5d5c379000d2ea61ab8002974f0d540014ba586a6000a5d1c35100052e861a78006973f0d340034b9d8696001a5cdc349000d2e661a38006972f0d140034b95864e000a5c9c32500052e461918002971f001c1908004971b001c18f80049717001c18e80049713001c18d8004970f001c18c8004970b001c18b80049707000c18a80009703000c189800096ff000c188800096fb000c187800096f7000c186800096f3000c185800096ef0c1c0044b7585ee00225b9c2b100112dc6157800896df085c0044b6d842a00225b5c19500092da60c9800496cf06440024b65831e00125b1c18d00092d860c5800496bf05bc0004b5d82da00025adc16b00012d660b4800096af059c0004b5582ca00025a9c16300112d4606d8004969f03640024b4d81ae00125a5c0d500092d260698004968f02140024b45810600125a1c08100092d0603f8004967f01f40024b3d80f6001259dc07900092ce603b8004966f01d40024b3580ca0002599c06300012cc60308000965f017c0004b2d80ba0002595c05900092ca602b8004964f01540024b2580a60012591c05100092c860278004963f01340024b1d8096001258dc04900092c660238004962f00bc0004b15805a0002589c02b00012c460148000961f009c0004b0d804a0002585c02300012c260028021000d2c1e002801f000d2c16002801d000d2c0e002801b000d2c060028019000d2bfe000801700052bf6000801500052bee000801300052be6000801100052bde000800f00052bd6000800d0005) (ReplayFast.packedGroup 6 0x1e626c3cd870f51370e09186b3024d370626d855496a302f45a881249b7f235424388d69b7b27bc2bd89f09b7701c46dcc5b50ced36de2d28d230b2a13f45f84db59a8e066c2ca4db388be042c5fa8db1980a2fca6d7c90f097a24326d6c8e311ca235446b88c90d8e23026d5c47d0cf536a625c84909b4f0e5c2484da5855619f26d1c0cf04b530ce64082d69863033425a867a984315dc2b98690985f0aa406f8290985b0cc42834cdf99be1a1261ac3fd0881311e0f8857b0cfd31260d6867c9847095c3404c1f97ee0ca2612c5290a4a2fc260bc99b038626726cfcd9f182e309460f8c511066308c6248c47186a30b46178c211026200440a87c30fb230c43e288030f2e0e7433a4c318f3a1ec461887c50f86200c40087a50f4e02341d8867698631efc3d687bd0fa61f9461887f8988f311c3e687d90fc531263ec8c490fca1fec61a8814982f364442e4d9f90e221bc6cf885f182e21826cfcc51105e31646308c299b22216a628cc511852309c3fd8d9f18921f9a614c811184e1fd43f587ed101e200c3568800984f367c3ec87e29b4331143e44d9f988a311c3e74c45988a367c6d08c27185236746194da198261e6a6cfcd870f5536766ce86770ed60d0c3b44d9d8ed234ac3b54c079236301c48e4d9b92ae30144ac4d9992ca351c4b34d97945216dc5134d95950e34cc5444cc999922acc16f8ab0999333243424c4195a6303c56a4d9395b6304456e4c49988e1f4c6248d87185e1eba623cc471b26304c6204d939b0e1eb2609cc130ce936464288d9110a210644294d918cf2214c0738682972719f44a58949172606243404d8f80d619fc2d186749b1b086c5a64d8b8cf60ff425a84829b1323540a988d69b0f1e9464d87a69b0b20044018d8387be0f645fa4ca38cf60ff425a8ca29b0313f42d2832f0a0d35fe6008bf29afb169419c84fb0a0d35ee199842c9af329ac1348a6c9aef14b41af83589aeb2e845fa4d738d0a18ac38786309ae304f433d4d6f966e2cec0904d6d968e2d0c0904d6b85a21a126b4c03b193d359e21386789acb00fc0d34bab8cee0f0c5d58d63879a2fd26b0c10d021e2fba6afc63f0b7a18ca6aec4a902b219e26adc3ab0ce9356635281249aaf050405c81269aab043c0334d538532088c11f4d5184c609945f94d4f846a08cc5f74d4d8cfa06b40d886a30b7619da6a5c5110a322fd26a4c67f09b61684293863f1a85351e34181a10cf9351633f85510e12154a5d5c67707862eac1e04d438a9a19fa6a0c2db04420b5a69fc141027534f609a8139169234ee0a18bf29a730f6c1ee86909a6f17bc2f585e90bda2fd41ea83d70d2134d653585f114d934ce14d86829a6302ec6574d2f83420a2a696c683051a1b3c1434d2b808a19f2587c35f0749328629e8ca0961b10542398492961700cc33a867919ce00cc33c86751a5219dc5908b0b161a30dc587809e99cf12946734d29871a129420884bd0929349e236846b1a4b13ec5f84d238a76348a5e5cbcb1a4713ec2ca4d1b894a346a664cab115663324322867e994f12946534d21896e11bc24b4d1f894a124a68ec5830afe2fd268dc411070212e424a4d1989a60b940f24d178be617dc3484d15835619f2689c88b1141344646a814711ad343e33a83b5077a0eaa686c5710dde15aa685c09d0ced3426208849a9a0f1a0c11682a319fd34162aa867e9a0718646804bd1974a2ed45f84ca9844232a25e5cbcb17a2141a680c683050a1b641444c3b855230ea67fc2850d0533f654d8c0b153933ee27085da99f329ac53685fd0bfe2fd267bc09f0ced33d633b86a70131326e64d83750ced33ce4e089d699e328cc6048a3499cb2af46724cef8da60b4a676c4850cf533ae11082cc99d30e3424b4cbb8cfa0aa40d54b0f806619e433a8b0f197616ec1ba809319a6339e1c084111949334e1cf83a119a62c42663ccc7158d33966638ac499c717ac2f4869099c3087466a4cdf85aa1b0c1654cdb8bc21a0266ecbe117ca141265bc675094a0e041d34cd797aa2f5c2824cd38dd60f1a588c39f07420f125dfc679084e2efc2124bdf97622f7c5fa4cbf997e19ea65dcb0f006619e433a80350b4a32ea587c033006a2c3c5888bff17ee19dc64d8cd319ae1a0c34286790cea32dc18086dd094a10442d285b7071a124c2cc83a7092a2e9429785350a362ebc25a8bf10cfe19ec33e8ccf176a11d45dd8bb917ea10942168613086e0b8414582cf05460bc434084df0bb532de33a85a50cf21a1465b8675094a10446588427177e19f4109838d074e2ebc5fa8bdf19ba1a1426f8c8d0ad214d428d8c830cb219fc66d867a99bb1a04151822d0509336e170811105a12f7e5ef8be30a09336617082d099af00cc01a8cab0cf1335634282ef195132f632c8cbc99a719d433b867d041e084c2d2853119a1324e3288c8d19262ec45fa4cd1871a16625efcbb117bd333e33c844d07da10b2666c44f08a61a42665ca6b04ce29b2664cab105ce2aca663cac1181a2b0a662c3fd0bb5330e23b847317e13306644862a997f194c65ec3fd08f932e629c8cb8996b32d433a4cbb8cea12941c083a4994f10446534cb98a6e2fc265bc61304420a1a65ac3a50de60e8a659c4e30d0132c633c84250dfa108a657c2410d96090a654c685022232a25efcbdf17e932b606782a501fd)) (q (ReplayFast.packedGroup 6 0x27144e74ebb8cfe16846a14eb98822128424c4eb7883a0e6c2484cc9949a297a609ca43143a304a620c9f5141136564e589e49cd7272c4ef4e73934226da6cccd99131531964bb898a9b3725dc4c84c07980e366a631c8db11dd39a673488c498bf22bc4624e71915e232a625cc4b114139d6432887c9b23364443b4e7990ca21da740ce7f18263a0450f4e7f9cfa39fc5054e7d9cf639f44fb4e7b9cee39ec4f04e779cee39e44e64e779b5e39dc4dc4daf9b5e39d44d14daf9b3236bc4c64d999b3239c462f8c63127d36666cc89789ce339c46328e73120939c67378e7111e139be7368e6f11b939b67348e6d118d39a67348e6b116139a66258e691145312e6298c4b1119314e6c88c5310f1364662d8d9110cd36ce22d81091b65361e181817e98a331443f88d871b2a202262dcc5118b631043f94cfd99fa3322743ccfd1d0d3a0e7418e869d6b29a453c4eb394ce29e2758ca6914ed3abe5338a769d5b292452c4eab9492295a754ca1518393a9e4f68a029d4b27ac5014ea393da2802750c9eb14013a7e4e089d89d3b270c4ec4e9b932e26b274cc999135d3a5e626898297272e4c4c24c1991f2306274ac8fb18313a4e46988e69d2323444734e8f91a623a2746c8a91175367e6cf8898988b367c44b4c5198a231143e54c518f8e1f82635cacb18d5313e5648c6a98b32b2c5674c6195922b3a745ce8b110130a6745887e9b3f3a2c6cf888298bb31744344e8b9d1630a46308c59189e31444184e8b98ba21b2744cc5d10d531ae5668c6a998f2afc6634cc9955e3322743caad1991371e5558dc69d0b2aa46e34cfd950a33f2741ca8319f936765408d9c9b2f29fc6ce4c3d94fa30f260eca25183930fe5118c3e99e328846788d97145933c66788a389d03281c73fc9f31cfb277473dc9c91cf326d473bc99f1ceb26246d7cd9912e931364a28c4c9727251c6264c559286315262bc94118ad366e49e8c5e9b33318c6cc8d9b12762e4c4a64d9b9b36256a6cccd9912d130664858c1898d324246344c67920e319a603c90318c9318e7398c63180e24046d78910980f301c48f4e7391da39c646c8e6f918639b64568e6b913e39a64448c4b90ea314e6c8886298b7201c6c34d919b2a364462d8c53105220146254d919b2221526cac7ef18831f1c3ee4c438eb6310a6c9c759188531ae6358d9318822b626c9cd9315c131ae6358d9518822b5a6cacd9315bd33f667e8a991b2a2a3a67eccfd154536766ce8a971b2a2a326ceccfd154130f661e8a951b2a2a2a61eccfd153d307660e8d97146130766788a3c987f30fc6cb8a2e987f33c451d4c139826365c5154c1399e228da626cc4d18262e4c4aa4c139b36258a626cd9912e1315662a8c4d1726254a626cd9b12c131566cc896e98af315c62a8b9312a131566cd895e98af36644b64c5f98be315c5c9894e98af366c4ae4c5f9b3225aa60ccc1918be36bc48c4c5f980e249a634cc6918be36bc48b4c5f980e2492633cc6718be36bc48a4c5f980e248a632cc6518be36bc4894c5f980e248262ecc5d18be313c4168c5698bb364442c4d879b0e317462a8c4d1055361e6c888569887310c6c38c13187e307461e8d9c9ccf2a446d28a929ccb16ec33b82130cf934f669e867a9aab2fe40388d549a6f2fec07480c9015d369e25c8da69af719e42288d7a9aef2fe46bb4d59828202e46ac8d56981f303c0ad83049a6309946984d5f9abe1a1269fc67b018a34fa69cc5e90bd634e469b4cd399a619da587c675070a2c3a588cb110ced30e66028c3898f32fec63c4dc597c22f946e28cdc9cc719d41d386ed18f9398633c80f70d5e03e272fc68505a61b541674cf599ea342a72ecc01010d396e16986849cb30b2c3424e5785aa1a1272ac2550d01394e241867a9ca3120433d4e4f88fe19ea726c42d0cf1392e0f2867e9c932ff42664e479816186a722c5dd0d01390e2f286809c83177c3404c0d981a198271fcc0509f138f62ed86809c77178c3404e39981e0c1271bc3a50ce938d61d186749c670e9c33a4e318aa619fa717c54f0cfd38b65fe81709c57154433f4e2997f602ba713c1e70cfd38960f4867e9c4707ac33f4c0998120862710cbf900cd387e5fb80309c3b09743404e1b84b61a0270cc2590d01385e60180dc9c2b03dc33c4e1397fe016a708c0f90cf1383e07d86789c1b0a1c3414e0b85161a0a704c2890d05381e5fd83ea9c0b04dc33d4e03827219ea700c13b0cf537fe0d4867c9bfb0a3c3414dfb885619e26fcc4250cf137de60786629beb06c433e4df3834e19f2608cc110cd537c631586849bdf18cc3424ded8c5e1a126f5c62d0d0937a604b86769bcf025433b4de5859a1a126f1c3c50ced37865fc835898570f2433b4c2798220c226d0c67908a6182c2144dc58e1a142a627cc4f0cea371440587d91002200c40683d30fda1fc43ef8da10f860e3c3e24dc59b8a309c3f687eb0fb21f7c6158da09a3b27bc68e89f09bbf124c38084969bbb12945864ddb81ea19e26ecc199033e2fba6ebc6850ca611bc6b94dd5811602245f74dd38cf2359c5df846118fd32de33a8339196d37462c9870d0b31373e4428455110d37361128bee995b2cac58f8cac9b97026c33b4dc98d060a34368828a9b3b36743b64c27984e1fd2664ccc9156d371e6648ab49b8b309c3fb4c139826) (q (ReplayFast.packedGroup 6 0x347e76d8d1e9feb2df45bc82c5057e3fd45bc8bfb060218a46db86749feb3fd433c8edb0926129433a4ff581c602cc2988ff49ff312dc6d54ff798623ada7facfc30c693fce0218cba9fe31a0472186fb1c813fbe0718679094a377a7f6c299047d3fae25280b30cf13fa625183631c6d3f9e3408d15193a36942718e3c9fcb11bc32986349fa738a47d28c311fa53f8e5ff8bf49fc3326c6514fdf89c23922769c5c31da5381633d8e010d4e38127eec0430ced3f6e1c685a50b293b4e27d8ed29fb310647054fd7837e1a3a7eac4bd02be3f4e7cb8ee69fa310446524fcf97e232242708fcd89f639227e5c675067232aa7e1c6550ca23f0a7e4c5bd1f8f194431a4fc18cf235747e04fc5964e2c847084eb9896a3ae27e1c6811f4a19ea7e0c0b316453efe07180b11c522d246ef84a3095a04927decc371672379a7ddc6771b9633d4037803b1aa13ee63428f1f0a6237b27dbc6531be13ed644288870212042c5f94fb39d123a2c44a88931ee639d26b1c3cb1ac533ae34282db19d53b265a28b3f02393306342865319813ec63428fb1046a3b246a74fb18d0a0b8472d8e57022a31ca764cc731d913aa60c4867c994b0e5c6524e819d823b4a717c67f1ece38ba7a7c38d1bbd399e7338f4e9e13399c7844f219e42364c6218f1d1d02290a7bccf791d51304e7908f79182530f67338c3c99e33de46784e899b263a22603cf1d180d315e78e8c5698ab3c7462a4e979e3a3a5a614cd93185131766c98c5c9d17364c7454e7798863c746c98e7713bd36666218d931e3a3662734cd93188639a2736cd93188639b273dcc431e3a364c73d4daf9886364c78e8daf136d36466218d931b2139be6218d931cde23ba625cd931886312a629cd931886314a62dcd931886316a628cd9318863142746cc451d193a0e7338e8299fb399c67e4e879cce3a1a6cece671b39365e7338d969d5b3c847564eab9e423aaa61fcf79187d30767bc8a1718393ebe7908a449f5b3c845234fab870a0e245f84fa98b5a37da7d3c4dd02f619fa613c2f3054208440b082ff184d3e960668e289647376c5918e0e9f47033c7004b959a22238a5d5c67717120cfc5d54f9f8cf235ec19984511f3d3afe235846d096a1a041fe8ebf17e23b845ca8c349f4319e47268f9f8df2359a7cec683055203ac67f4f698b463da27cdc8d502a2235a7ccc68508de19546f84f9788de19ea729c67b0ca60ff47294f9590060f4c4004d2188de348425b86ff09213e4e25c844a9edf29ac7b78a6c9f2329ac53686010c0632127c7cc431b26314c6e78d12982b13740f18c151a853e3627e8f8b8b4216527c4c98713563e1e4c78f8592e625ea7c1cf211ef2292c4c3897d131e26ac4de89d313ce27f45088c3f148e294c7bf8a4f148a33c450689f913c6273c4dd8f81934e25cc6324f7f9cce29947a68eb51d0e365c6cfccc71eeb3a146728f769efb129433a4c459b2631147be88731ef63dd46cf4f7d9852367a7bdcf4110bd3c863418a3f044e29026c9c8250182209a733ce670d05310e62186750676364a78ecf1d1e4219fa7bcca1b143216bc33a4f7795a231aa7bacc5d1d153c06780867e9db30e541a08ed89ee7373c4304e55854639527b8c0391616387a7b7c6070c0a2fd27aecf5d1c753db61c9839517e13c0e78186749ed719fc26e8f6986c6350a7b3c6ed1a093d965f18bdd1c5d3d8e0bb8f5e9ec314245ee85069ebf06147164f5d97b638f27adc2d905ad3d6614c8e0c9eaf2d3c5f94f5583722fca7a9c2930d1d3d462268bf49e9f299475a8f091e9b29cc53a8ccb14b629827a5ca6114dd3d2646a848b11ad3d1e6e7888e98a31f646284f45934a3d0e4bd898e9e83221408288869e7f31fc6868c8d09be0dac5fa4f3d97ee2fba70dc3f91c762f1c2244c238d02308c3668e1a9e7719fc26e866d02f93ce66308c4e973330d41fe8b989e6f221422f88869e6b22ac4594ced8cf60fdc2248bc519d93cce33d83f71ca62f142244f31975a2fd2797c0bf023d3cb616e82d69e57235424688d69e5302fc1214bb19a0a2ec46a14f27833a065c5f74f25938e273a791c88508b6221a790c93702f624e278fc65105ea1a0278ec93709ba24e2783c2611e0d3c6e26d85d497332e642244f199c0e2fc278bc4190cf13c564f389fc9e2727f45084f11854637f2787c1871c593c365298f0b94c629ca623cc4717e53c267418d97198e3a146308ce5189d3c1e12f868e9d973b2c3414f0586ba37825dec32b183d2f265e48bbd1ca53c0e19a83cd1ab53c0663f8bf509aa38c277fc683053234b26f1c67707960dac6f14efd85c23792617c299185d3bee19c860f0a0d3be61b78de09def19d42d583390cea0d8c2578e369deb19ec1fe83730cb236aa777c4a51ddd3bce70286b51c053bc65f88ee1183d3bbe208849c9ddb11dc76d8ed919853bae1138ede9dd3107c2484ee789221bfc24b4ee5865e307a771cd5d092d3b8620e841b17e13b7e20f8e0c9dbb038c5f74d199a3219fa76dc417082a2fc276cc331183d3b5e33a83610796321a76ac5bf0b822fc2769c4d11c913b462f685ef17e93b3e06f86790832347a766cc150ce93b2e70686bb1bf937361118dcc9d931a1417081171ad53b1e080810317e53b161c88de09d87068c0d28bee9d83170c2e28bf09d7f2f345e98e3c9d7b) (ReplayFast.packedGroup 6 0x315e3428deb0e0a37ba7d6c99b0a2e26727bccf791f59307660e8fac9d5730747554c6798ce315a614cc2911253ab674588949f5b3eb47564c4d9f5a295273fccf113ea283a609cc131e3a310c6c98e7e98ab315478e8c4d1309412662a89809f5f31544bf4cf199e23eba61fca13187d411e32f82f50cf53d960ac8679096219d27f3cc9f1fcd3d9e33e86810bc6177c30c84e3034d2cee6408b3a9d032e047404e1b9c361a025f1c197038a3d8a7dcc2ef1f713b662098ed897572e1c5d54d19899e34626d1c68105de368a769c53b1da53f061388fc097bb2f7433f8be31ece3d927a3cf471ceb3a2473a50458b460e0c2cc50438cee01bc6e550418ca237ba81fc6551bd940f62348deaa0770cd428650399a9e38b281bc11d017e19e281ac38d096a11bc7775033942230fa818cf6117e940be7ae8bf4972f2e7c5cb844aa05b08a41158bee9eeb083c1024c6d8b4631b27b7c38f0ce93c8626d8efa9de73de47554d6f9ade3bcc05f8678968b34d43404d8f9682363c3474c4b98a6312c6898f4110e540a68148dbd0cfd2cee29a8c730cfe16d42d1859899ef19dc6e586a319ed2cde59b8b3b024536e64fc90279f5e28346784d3d960e2c0424a8493097a1c0c69e806f0cf52cf62528b929a8b16846da4ef39ade1b5429a82b905660b0477985991a8a046c59e8411204e40ac6dc867a9c07028c1e98676967b35bc6a2811b05720acc16084111679351615982c1168e0b0415986d50a6a3bcc6b782b91a8a046459b8675094a10447014d45967e16642ca8db91a8a19ea5a3cb43168e048a6a2c4fd09f6351259fcb3f168a048a7a8c4511ea135166ae84b51dcd3bce2d286749b732c1c5808d3b1cba01bc6dc4d5d88da11ac5f84b3d968e2cf46ae5027968a2ce46aec1231aba380a814c9ef03e627c25cec8031002028c33a8f950ced35be16082b31ade2e7481486790cf64064208902aa0432cfc8104d6f973a40a433c82b3058235bc5838b01057234ec092867509621044701502b9aba2e4e24a870309253c4e4f38f13187d2e761c686749f67332c67c86809b1f266c6c7899c968326744cd81bd0cf9363e0e0867c988331046094d6d882212d424c5029a0521b546b685351ba140a61c686749adb1f1416082b31ada27bc6b78f9b1802226c4558e8d05722ae436a8a0505862a9c15e8711136640a4766806b1b1e2cfc5a0867f138a1f642ca8801024a261c62d81591d123ecc47588ff190e38dc4538b9d116e3a4c60c8e030842218473a85b50fda314c44888a51166233c6d688f518d231545c9897312fe264c74c8cf31fda26a44de89d320563a8c8138f790cf6230477988c910e6237c62588f30d0629ec62f8c671a8a318c62b8c7f180e25ec79189db131e3c844f389a513fa26ec50889cf187e278c7d689f91d5a28347c18cf11ede3ebc52a8a511d6229947ba502b968204940ac8d6f1c06363c2ca84fb1dc140a616082b3023e04840a1867b02b219d436a8ddf08d611b48124fed8a0626726a2cd451c623e9c7f6502788da377a7bace8314e6331c6cb8f749c07125424984bd0e06380a812cfdb1a4b13f469250239496293a810cb450241407e2d1859ea03b124437a8498a0370f6433a4c238d0209940638c229eef274c7518f791d563abc7418cc71eee33947428d9714e6298c5298fad187e28444fe89db13cd406608f8b410249405e33d88bf1b7e405646488de9e1b279c7bb89fd19ca28447428c3f1b2e3eb4786501394e6365a808c59d0dee164a7b4c6431ed134ee0a08d3aa01f071c17082d69cbf1a1417781111cbd32f665e867aa01b14bc2998bf0a0172fc466183990921363617281791b1940261cb8bec9ea70a5c7a94dad91ca36b445f88c8a00f16842938f8d1a462fc2802ced11c752fb629885b51ba1357e3288d5e986339942988dd09f17149c7c54fc38826307e1968c1ea0033d247958bf49fef19d42d283391c6532ce29385a30b293aa67548cb29f8f32247e34fc184ce09bc3408bf30bfa3f8a5a4cfad14a5400e691859509fa330a7facff517f60c0415a82bf058a19d41c6900308ee18a46db4fbf9d9a04827f7c36117e9400e05b90030cea0e347f78fbf1c52128c25684a5024a19e45a4829904863f041378bf2a00719d42d286751f7e19d48018ff7071a3fbc7149001093e12ac7e1853118613f0e1c68fef17f63adc6508fc30c693fde1c68fef0c42187431d85a519a216547df849f0b6616c4671868109f63fda618ccd118622fb434085b119c53efe1c68ddea00719d41c68feb1bbd400633a838d0c4e40047f58dde9feb0ad415f82c51fea189c33a838d20023fac6ef50018cea0e343138fef0c4a400480184ad094a19e414c8243047e2c8c7df8ffaa00719d41c68ddea0030e347f785c30b7a3fdc3404fd387360e645f84ff797f638a47d28c1b1fee30c433d8bf106e236aa7facff5071a19d27ffc46f0caa18d27fecda505461a043288e429feb0c047fa82b5057e0b147fe8675016e3f0c5fd8ca11ffe38a460d84a51fa61a0472084e11986377a7ffc6791ffe377c0ac84a3023e3b348008bfb19423ffc7148c1b019a1a0472084e117e237842b18dd0a00319ec6db83711bc13ffe5fd84771b6d3ff633a8bfb06023fd46508fef08ee36da7fdcb6917e53fd65fd830116f23fd43108db70ce9)))) (q (q (ReplayFast.packedGroup 6 0x2cc7144efd8d0a071c77e4e17818e385a733c0bf1ccd3d6e1758f5aa1a72c2c8694d999b3239ca871c5f50bf61a42870c3df17e9437e4e889e29cef17f45fa4f39998e339479c4e859d0a3392678c5a30a36312e1c185b50b35411628d85b52089399e174863f047d36b67b28492a17f42fc6d650c5a18a399a5f0d0bf17c2312a861d0c3217e2f846784c13a1862f8485f8c129eff43147bf4f83a18a430c7c14f8fa17e2f847c74f09a18a3c22739d0c31ce53a7e8618e9e99e7430c6794e8ba1862f8485f8e8b1ced36665f090bf1b3139a65f090bf1cd139b65f090bf1cd939ee86190bf17c23a2c73d4d9197c23642737cbe1217e39ba629cbe118a531465f08c509a2742fc6894e8da17e3a32622d0bf188a22a445e4cc7a18a331a672d0c519c9437686189baa1b742fc45350d9a17e229286bd0c31379435605f82dd048d434e01b8e1e9caf1a1472b86c51bc9434634083f90bde336a867c06f1bd1433605a8e28a19702fc16e823e9b5f42fc8618be1130e36ba6cfd0c51d0e367a864cd11117d431e3428641207942ae26d90aaa12302fc84850c5a18a1a0455c865b1575431655c90471575430e4d8853513653fce7f9867c98fb321c3738c7ca18305440a78bf29c5719fc28d85a31c5542fe44d90bb11392e5633d88c1119a2e5285ec68505b6071c6f250bb88e2044c33d50b98d0a0c040e38ceaa16f266c288899ca16b091435982409c9300ec0548de8a16734ec6e150b1886610dc7ae4f0d9692298a5eacbd51e1a42c43424f0d97aa14c48588dee9dbb039476e4f778b46155a74ecc651e8b318c6034dc597b21a0426f8ff10ae216c468b4be58716169427e859697af2f5c5f28ff09b5b2f846e786791f6a2e746254c7191aa052c46b50159156344445990149e8f0b740924be784420b747944bd997b22f9c7f850ad8ad61c442b450a9871a42a27e6c56b1936379a69bc0b71a6d35c669d8d7098b72f8462d867497c31f0c7b787c497ab2f545f08ff097b73ebc4c950b1a1622f6c7f88be51f9a42bc856867497530b6c1108ceb0d8a395a7e6c52f1f992f6e8588ff117ca26745f389f1171a1a045c48ed1149617f44b98bdb19f2296c55d88ab0226344416e889b1d1a276c34182211e5219e442f8ba918ba2dec5c18bb91d5a3d7445388b70cfa261c53d8e931e8e31c4628867519ce1fb27a3cf47114a22cc4678dad1d2a3a5c74d8dc5060223ac5028cc31aba23d455388c118d223247d788df132623cc4d48c671e8a26fc74e8f771d42271c779851b1d5e26cc74189bb198e27547864dc58442371433a4ba997ce2ea4859852f09f63922859cbf117ca42b433a4ba78a6a33aa638c7c31ede1f126e2cbe50b4a0ce42868dc51a8e34cc6384f2985323ca25d4cba9174e15aa858c4df0d0142be232846717e12f6e3408bdb09be3fc27cac0bd0241316e62d8c511f2a1fb2856c32f09fa16942864bdb8d0219ec5c48b8d1da217f4341846f0d0a08845ed867905320b747944bdb97b62f848568be517c213f4198850d0b4a19d2856d0ad08d64032856cd5d1a4e3922855c67f0b423412854c4a509293b6627e8ed899b7336c3858e3aa14f03a40758c809cfb03940718c809deb19ec2608ef498872fcc0bc8b4c9dcb0e2c7724f1d8946377a6c9c4691bbd388e63388df11e53da67b4867e9687392c5a18e2299e33a2c6788d931e3a310c73e8a0e98cf3a2c6334c139d16304a603ce8b180d31a67458c689d2b3a2c74a4c199d1630626ccce8b1b3136be7458daea14b19fc3218d42a1470e0c2d2859e9ccf296c3408c4d14c6399c75a8a4f1e12292c69a8a729a4f13f469350a18d06086c84fc2991c15427669982991ec20ce433c509b8cea16ac19c8e36a133066c1548d00a12f26547c450958d0a14c46f85093817a09941214f3591c636b46df8f34a1230b9408f508f844e1a0a838c34120e133b633d8ced0de23cca846c6811c7a1c4c7224eb988c63ae27b6c5b51ed93f065358a6d0bfe3f02845c99b133a305c7aa4d078c7e3f22788c6831e221ae46834e07a00611cc7e94f6d9eda2fc427e859a9bf739343748dfa9e032e245c68f00a107335c2b84c7998f2420c7034fef9fde19fa72ac6811caa0a8c5a58e1ca11331fc82a836d1919421e0a0812498eb330c7e44fef9fde31d2842c46f20c941461a09050a0af19fc2ba90569cab395434050838d02306c72a50819836381283fc145027e1a3a83ec67b0282031c702507b8cfa37d43518c48a0f3266c6a5899ca0ef19f415680431be541d61ea83db19f13a2e47f8f6511f93ab67568e8b20e621ea745ce8b112541ce44288870d7e21ca7e0ca6b1f8229b2838c3891dc941be1b184a31c6d41b65cf8bf496a7047c5a981209f4b04341178fa4a0d7047c834c6c10239419e6d282a31c75419625a841f0921324634082ef1921418e27e8bbca0c31a146398efc9e2308b47884ca999521a1259bc67d0086083c6f94b4786be378259fcbf31a7601ac59f8b47166e397282fc8611cea19e444788911e8221cc73c505d8a6e323a82dcdbd13f1416633c844d07e637ea695c3431a5619da82bc4d91c5d415663f8bf509be15c2829c4d11df541462608c34a09f049435281269d1f23540a788d69d273a4c74788d511ae233446086c7117d41362d085270b3d412e7198baf1c6d) (q (ReplayFast.packedGroup 6 0x463e4be897321b9460665e8ed49e6719f477f8678a31b13f433a838d0b4218fc2a0918d0d72172c79991810ab216628c6ceff0cf9462e34084fb09fa31d472b8f32a31332f476a8f329c6f1a0427d84fd0cea0d7c5f883fb1daa174c66d4f338d0213ec33d8cbd1a4e12d41fe86591dc23cca5c8c3f92119339625c86810cf6328c1fe8b990ca60da470d5089a2e23d9a799cb991e6530d66d282a921a21a0433a85a3071a19ec32c84b507fa419c84685e909c23b845cc8c351e66422470d8d5d19ca0d845c88e36a30f0ba431f8de4989f2fdc6a74c6198c2313a8c2c46909463d3a8c1c3f91c8946063408ca921aa320c2f88ff11daa172c2e68b4186be350a80bd01718cd45b622b84590d213fa633a85ab065e3fa27bccefd0db63362748c6db1bc931567a28f491f36315440188011b0a02a46028c2a9f1b314473c4e819352436a61ec9db1cd538860388e2099b3071c66c514b93f2452c53951798cf21a0c13d827522f2432a6e3ca5114c229d46cb8cfd198e31ac6e38c3d199629ba683cd071c0e13ec2708e8096ef25cc86e517d89f644328bcc683060245e48be88c10cf623ac53d82f916ee218462e8ead188a19d43ec838d1fb6316c33e89871f1a13ec73a829f055221cc87f8e791156436468888b7172a4054748914318ce3a5482489931d323e2486b88eb0cea0e347c68fdb09f643fc43087d918b639d486c901518ce044468888ab0b4216644c3867d0d0234d452d8a050cf236f42da87ed2272317c7a2897d13b63a844b990dd18ca360c4f389fd20663de4757916d017e0b745318c4d204e27e44f189cf13a227147398b41182e44a47f6907f22ca04847b28ecd192945fe1af9024a2f31a0c151867c9fcb16f47f250b790e6218433c913721ba42dc8949178a2fb45f434183011b4a19d47ed84fb0cfa0aa43408659096a168c87e838d1dc2165475f901ca2fb1a0c151867ca2f727a44fe50dd9b3643744c38c64a2f344947368f449cbf087416e8e5ea19322ac7368f45219239ba63dc67b02be31ea74fcb8b170a3fba87ec38521f9315643086791e8a39bc7958db39b662212874c88521d2221a88ecc4d14c6332c5398eb522393a5674a8c549833306462a4e979d2a3a5a62ccc191d2d331e6638c5898c3331c63050d7a1ae3a7a6c1d0d713a9436e86b89d2985330a486d4ead9d5a436a634c8f718d1436644890d898eb14c463a506fa0de19d2875d0eb0cfd43d629090f4a20b441433a4bb1976219fa5d4cba90d093f7633e8e650b6a3f7468a5071883a41c284cd0990d0530c61078c309b1b2c1c5828d8c9d032df47404c7d98fa19d2772c4fd1dc9336e66d868097c7087c5f14cbd8cf611b41b884b519792ef619e8bbc9e27276c7894f01841641fa71ac6751c6a3c046c150e3a1c629b28bbc03b015230da7fcc67b06e63fe28bac2dd1bc938b60c08e2c980f01c46f34d5580d23552737ce6f180d45ce4c989a8a2e312ac24f8ce2a2df17d453650cf8cee380c867516d9a6a459c8b5ca73154e44728b4c9db13c53efe8b28f650d5e3efc71b4e3f98fe3b4471f8bf4a2cf330c6834bab8cee2e245d54ce58b6616c4255849f19c632142fd8ce49fd33fa433a502d85ba40b46f251659ab20b8459f4f2f85ba3cba8b1c5791c61344e6898e70a2c30d042204f399b2e30f479c4e3f89be136471f505fa0be436286ec9a721b9457e25e8498a2bb12d480e515b900602a44005159900244660559118a2af0f7c6ad51559806422a631cc63180d35fe5358a6d19f209c41378d7ea2a73614888515182be379a8a7c26f0489447e8138c4d14c63dfc75a8a4f149634d488f514da0662d247bf50bf989a298a631d12d18c544e63ec88612272344c60290bea297298c61f8b48a293263c89b5147858a0ad408f514598062fca8a1c8f518d1450623184a3092d44fe6ae84b720393d1e05f8f46a27b12d46ae901ca277223c86c51398fb219d443086791a262f847918d849b6736cc4435137934a437289ace791a2544ce08a811717dd44c609086af024544be68988b4a25b344c62f4fad933626747d685130d21339605f82dd0479371e6e38ce49d3b3a74739512b98be3d12894c99b037226727c0cf8121b943ae31f90eaa24f2e6470d5001985630148005125910a221c7da8c0121d144865a48aa722413cce7998680a247278c6dc4c6791e6319a890ca63223f29cc88ecd971b3d446e88b823ca23302b43474b258cf2040c5928e60a05f3aa464e4e1b9c3640ba785ceaf16923c2c784511784de09c45f95115866a14225d8c4db0c7e2ec2889c4b50cf5418e19e9062a22325cc6d7510f98ca39ca886c4cf1fbd40f634286432079442e34281c71751440634084df2201304625d8c10a21311bc6b6510780de2fca714c0b71c5142c68588f50a20b0ccc1e68e62a2072ffc69d51018bfa3912686c4df1a1943fe8578f1ca1fb11b487a50fb8c9a1a4287cc68107f217fc66d50f78cf211441998d66a1df21cc87750f586e22d1a877cd9121dd43ce5d28bf0a1e30d7c1b78ec49e7333f46e38f389e6304548724d078a3e341a799cf331b163d747988daaa1df344c7b98be09f03261c4be898f1f0143b62dc8c10a1d7136c6a15057a1a2415c7f750e988b6117c5fa50e781663e92615c8d52182235a5d5cd6317560cfc3778c2aa1cb) (ReplayFast.packedGroup 6 0x46668ce821b0d0146061cb85b52301467633a85ab094a0ce45878cdf0d0a147c8ce8fa719be1a1433a84a505522e848cc86770086147c2d58e3702be0ce4587838d1ba62c346038d251b46141a8ced025071a2c328cdcda30872359a71bce65041e33428ccc6750b56129419c8b0f196e0e04586849507724606692904c9f63037c8504d5f8d0a147c6af4f3382860482616cba119be1a1428f8fa7055219d42d5838d185a423c5ad8f330cee010c0af8c3104361a0432890951a02301c8014c2d871a31246168d7d19863b3c67f4f338cea0ce42d584a50d0a147c65b83811eba0f3c1e8821b0d02194468080df1e7612fc1dc83b31e7e32345df85770c22182c34850838c7a37da616c4fd1859352e34080cf1c312e8666f86850cf611bc33a84a5071a124a5acd15f1bcd3cee25283810929374e5aa8df2a13f037c84f4d3f8b6a0e5c6e84d8788323402728c67506c63f2a6ddc419213131266998dfca2fb03ac8be4da39a66382a66fccdf1a8e066c28d8fdb0ce9337e66f86770086368c1548c49060219d42d1838d18de3b5c6f98ea916aa36ec1c6851b0b46165425282dd04420ce427d8e510cf6044458790251a3e3b6c5dc8bbb092a38f464c81d9166a361a6ddc51b1be62d547548cbb0cee3b5c1c685a30b2a16642528221067213ec728867b022234dc0af8cf51bce3ef45948c9b1b762fcc5f78d3f018a03ac70f8411190603fc70580f1215a34cc6e94d8783a6361c79d4e3d8cf6320c177843f1c7931261108c2f05ba368c7d382a90a36168433a84a5067231245ac81d922c634047968dfd0832045c6998bbf1ace396c2828ba11906352c63f8bf51fba420a624c339094a168428d8221185e0b7466f86770086368c7d382a91bca045c6fe8d331a023cb4282841916aa05dc5df8c4922c6352a5c8c3f11bf139461c6851b21fa349c68f4e4f9c9e3944381867a99b70b741108381094a336c180904499b7395c6f2867b211a12dc66d4b3b81d603a459d4efb9a4a3bea66dcdab083233fa6d5d0bb0935337e11083970b6a337c25b851b0b4236aa66fccdf0602066c6d182a90cf633fc85382dd1cad3b461b785669b573b9c693859e99bf146c66f508d822a045c6ec4cdf8b6a0e5c6e84c3583c207646f24d879b0e07527d1c67b05de3e8a857c4a1215e124a86ac5a11a4a166a82ace751b9e44ea6d1c4111b452d966448fde9c5303a408a80cb1c512d865b08b650365368e6d1838d0ce93b5e5b08b6520f5368e6d185270cea12942d1900309253cb61548f9d22fa33fa8b7d16f14d5368e154819b060208846d190a719fd368e33a838d094a0c040cd82a919fe37f406f84191d9e125423784bd0cf6368c33a838d1e59368e33b820f0086301c5aa8b36980f19dc07580e917de37546034f2d896e19ec0888675094a441469983011e5a08e478f8da30b560ce428f8cb71dae2efc1dc9054a2fb03a45f750579bda1c5c6f5518d871a124a7cdc8df18d13d7633a8335079a38ca7f4c67507123fa25d6c0a917e536966d28682a19326a486b4dbf9e8a36fc8644e69a19239a46df8f449ca7088477f4cbf8cf61a0432983fd197e394c5cc8bad1eb93cae7958f9b1b6531ae8458c0120f133ee340841d1dc2322467d4bc986e615b2717ce2f1fdd308663f845d184138be26a8e2e9ebb38ec7ae8bc917e9315633b87ed18a9315e7608c56998f331c63551798cf245e411082992195462e17486431cad3aee088900ea2b345644014bab970e2eaa70dc9f9187d45e63419179055219f27a4cf491b09458625c9160a31341244c94fe593f630fa8aad15520f1341e2d08d069e333b8478c519781c643928bcd1790d06465c7f291891b4a19f436782210d02044433a838d0b42136c70d81c705c23bf48c386511f9216f475d847717aa43448c58bf5231a3b848318c749c371a0433a838d0b4219e470d863f1f9216f482b82991dbe418c8be8cc29c3719f433c8e1b1cfa3bfa70dc11105ba379266cc651190633627bacdd51ee94626151867c9fcb19ec8cb86750d0616846d291790cf219f415186cf0d023f948c48e1b21aa423c13982a30d0232f461a4e1ba3121a0c33e82a3232e19d46d291790cf2386c847827305461a0465e8c34a1ab071c33d868107fa12d426d8efd21aa337c85d8117022a19748468dab1b163c3c5d68bef1da22fdc71d8cbd1da9386e33e86810cf612d42d084db231a32f477091630d0219ec1fe8659211a137c2248b991c362fd476a8ced178a336c85d8e4f1a5a2e4473e91871a09435625a833517323b7c6998506a2c70d848b151898d0619f46d282a323113f9631f8fe4a31313f48c4868098ab22fc33d88ab10e621843ec8c5b1cf2315433a4cdb9a6636028cbc675232e3f6a75dc3610af2155a8c6c5bf2219439e07190e6a32f1a0c33e82a31b4a45e4110868109f613f433a84db0cf2465c8c68ebb0d0219f427d84fd06be3b545f883fb1dfe1ae43408cdb0be2435275dcebb05c231d479980e501c63ec48308c730d8a46048c551978d0219f427d84fd0cea168426d91970d0213f42d084db0c7e466407280e31c6e38c47d890610d8a46228ccceff0cf9465e855855705c20d7c76a8bf117f63bfc0728c7323152e463408c7f0abe15845c8519581ca038c63951939b5a047a62ad13918be31528c8cd4b0a09))) (q (ReplayFast.packedGroup 6 0x44c45ba81770cfd2dd67258e270b4e2dd45b68fd915fe2ff457e867d1bb238b47af86810b7a1944298867d226234fc7038ed69fcf3b846d34ed78cee3b5c6188fe7218234ec6c54fe78cfa00ec7f381bf18f61a3c0a68d8a9fcf3f9c68a829f07fa467a76bc38d0ce92d661808b59056a0aec16286dd1dae0c042938d3f0cee19f45fe85a11c0e2d645ab8b551f4e0ad416286dd1a0e05dc0ba82990cea3da41c680bf1c6e090c6ef8f65196a12945a88bf300762c8c13f8df29daf3b5c1c686749daf2d5433e8681054638745ab85271a7e19dc76b8e5517fa16847038c311be600ec5f98ddf1eca16847d3852702ee08ec80c847b21492ce631f855b0aba150c31a8de11d81385e1548e16a2bf0fec78c4b59856a3f6418082c30dba2bfc57e85271a0e19f43408dd91ebd3f6605f8d529e670ad41628ff5016601ac7994bb7976e1a1288fd0db13ce27f47509033183a273c4f189f9223d3cd64598b95119e3cd270bcdbb213e19e26a8cd5117e634ec70b515d9dc245726cfca731b2e367a6f5c6850a4e37aa8c8c3390c1e10ba5d6c68505ba08746f24fcd852a3822737c8c11cdd438e8718a6aa2a319dc038915096e719d42d58b0ea347086c6a88f2896b737345ad514b9d5e273c78489e3229537be1b38de09bff19f46ff86cf19392f262da8bc89f6b3ed46e78678973f326c1df8de6a06f128c172806b1eca129481b4cb59eca129480c80bf0cf13ede342846f1f6d376e33c8f65017e376a6a5d0bb08d244c266fc6850ca24252895c8ab0cf62304688912aa23b297488e86809adb044433d90bb1ad93f5685d8ee6a2ff349c8324b0d866e3e826ddcdbb161a146c6a24b0d871a19d25dbc2ef19312d3e6a881831c3936ee6dd8b4f176e1a1433a84a50a4e2c348bf4d878d0a18fc6c34bb7871a19d25a7c4110cea12946dd8685169e19dc1078bb71faa010c66f82a921360ce42d583611cc6352c3288cb5173e2e4c33d8def0cee468c7f98d5f0d0a3f5485a8b731bfa0bec17f8fcd0cee02ac0568bad04d61a3a7e6c203186d37be342851f0cee423c11182251bde375429f8fcc973f34cc14c8bbf1ace2e7c5fa84d52321352e2528677041e1a0410d8b930cf6352c69b8dd5030a41da7e9cd252145322e1af909a969f36ec3428b4f08ee11cc8c04b4f976e12e47734bb79b761a1466f82a91ede2edc847822304361b643408dd70cf60e5c33b8043041e057c7de8de7180e147c6af865100e237bc6e682e91ee2468c5f980bd169e08f25dbcf6f1b761a1415483970cee010c1078bb702be379c64d8d4b196a163c6454d4b8cee083c021815f1f7a33d41548681019e352c0c28c0701fe104422a8fd31b91352e3408d4b03662ca46a84fd39a660a6433a84a50672359a5dbcdbb0d0a19ec5db8dd70b92171c7e94bb7872e36ec342867b08de19dc10780431ede337c1548681213e19d4252838507122edc7ec8dfd16b2457c17d82ff16721a1428f903f18ae0ba485a8b4d014a029c7834bb79b761a142378d33176e19546b94bb78b560ce45db84cf17a52ede1c284a51db63eac5db8df897a72f4c2834d879d8237aa81ec685191240f26ddc6751b76168c2528d8704420aa419c8b0f1b46361c33a8dbb071a168c2528339161e401c16e8b3b0cee010c85d8221055210645c98495097a31bc28d90251be62eec5dc8ea91c7a32645988b5d166a45f26d1cda304420aa428d9025176a427c6584dbb860242641108301185e2cec33b820f1b760b740218675094a361c85d82a9214e0e346f28b93092a3f5433d8c0717fa330c1968c490872359a59dc67516764112803c473200d2cee180909904420c046178dbb05ba19d425283811b0e42ec15480eb01d22cec5c98c3319b619ec64182ef0c521a04882867518923d4a7aac1c31ea9361e1548675094a0e342498417082a361c612830122fd468e8d18ff2969f2d3c5a580fea2bf19dc021915f186d469668a91a396c637ca8bfc67522fe3f2a8c6c4a5231946867548df2a33f41fc33d4b319bce37cc5988b5d22f9374e0608120995b42ec2494fa395f62bfc7d15133a2664182894c4b722513e8e11a8f2c98f734ec0dd907e992319ec0af811100860aa43408c91030a060c0678c7b1f4645f469d80ff195a041c64f820d20fd3f5e06f8ec701fd362646a88d71b1230ac0a681bb1fad323628d8d3e982f0fc46925083894e420a894c46d1dcd2e4676d8b90a1ab146c2da90d4a31f44dc8c79129182e30ac7a250ab8a36191c2bb90aa9e773d446b34e359a8e16842ce4b618cea426c19c8ff706c22efc6b38f6120d93c862d58f20996b3aa459b5191a32232ea7a9d09b06720d845df8d0c9eb73d6c7a94d0d98fe34345fa4ba18cf635747fc4cdf99be2e846a3819b0d0a149c7ed8674975b19dc8678baca3232efc8c85199825604c4092503d8ca235ca69bc10d1a6d2d6e5f78d611a6d315e342863f18ad30b62528c2c974310445d0503f8d0a11bc81f519d82423b3484d4c2d9f56124a841c5a921052e865d08cdf0d0a147c1548c2d233a423c5ad8281207a46643288def1ae60ba485d847308ee089411b8675094a16ac19c9025196a19dc021815f1baa38dc7de8c371bce2d840388dcd1ee22fcc69d8c0302423b340f18e34996b19d419c85ab094a147c65b8cb51e760ee41d9853f1919) (q (ReplayFast.packedGroup 6 0x330c16e8e56a1e343c47f34b558d0619f433c82030cee022476e8efea1eb1a047dc86750402080c0fe81f91ede2ff487a84fd0d0616446a38679192245e433a8bfd0d0643fc0888d4716aa3f1c088867d0d060ba48c38de505ae3ca46ef82ed04762da411c8f65181e3b7c6fe81251b4e0a7c69d8c7b0cee00ec64e4fc79f4e2be45fe8afd1f8e3f648b38c349f8f16442c48d4306be3f1c81650f58cf6349c87a915c99231a0c67f86b91bf93f1e6618fc69bcb42ec17486231bc93ffe2528ff49c8f18547234b2b8b7a41027dccfb91f952db66018d1c9f733ee43428b6d16561a0a5b6cfb90d0a2db485d820104060b746f24b2b882208d41198dd50cea19dc89ac4a5194943be87791349f732db45d284731a493c7e78f8fb90e2a37c2816d02d0d092db6208918d0ce9468682b86849c3319f406f8d47055233fa879cbbb21e53c661fa83ef1e313f6617281771fb1457e34083fb22be174471d4e1d8d02387435b8e18985f08846174b7580d2043c08f5069817e0b94834909097d3050c5f44e159ebe0bbc75d4c4793e240a46234f5781be19e2591cb231ead2cde33e819b05522cda585c677041e010c7de4caf84363c1c6574e3985f638e2799c06b02412fa6035811c9bff044483f81249aaf42ec23784691aae19ea7cfc679094a10447cf4ff58cf2104482c4d719ae219ea81fc6850a6240fc38a8f989bd718fc6f55039a0722fba811cea91be54476552911d189a357c8118f7ea18301ac8985193a2d227fa808ce65041e14c48084f97897a057c7cb901ca26b21cc33c885f1b9e44d27b6cb7d16f22dec7b64f4989a23f7a734ce691e923d127afcf5f08e611dc29883010cea0e346db4f5f9ebe19e4208918d0ce92fee33e81751c592d3e3408b4f17e52c6e7668fca9c1727ec8134b2fa0f6345401d803f17e606045f74b2da0963d428a3cb21163237a25acc38d1bba463423b8db6991f16d46474ed7828638125a8d1090cf5321e0518ff69ebf0c047af86750b4a0e346918f4f0c52381a7afcf5f190e2f9c36e829921962da405f82b5058a3d9480c8b5117e63b5c1808b591ebe321c14c80bf1eca451c5f386dd21962da416282b520322d445f98f7d0cfe149c7668fa71dba0a0c13f8b2d165e19d41c685a31a8616643118e651dd2382c58d4ed79646129433a4b1b897a2c6a7becf651efa01a476e8b229c17382c6d34c878cea0c0464384fd09f6330c33e870d1a8e2d6415d82c505f20bf41c68ed717f214f46688e6517f616f48c9867721822c1c7fa8bef007e377c63a85b10b66127c25591710c6e1a4460591a50ca219f48338ffd18360ff47548cbd1c0a42246ff50c1a32619dc5fd85bd0602321c3868ed70a7a33447328b5917f23b7486084fd09f6330c33e8f5f058a16c42d98be91e9e32f47b284a522e23ccc8b28bef00762c2c70a4be9990e13f427d8cc317d20c046438bfb0e1a3b5c29e8cd1232619dc5ac8bf91dba43047af82b505760b1417c82fd0dba2dd48d0867d1a5e0a547328d4722ca00ec68a8df316da12d463d8b2aa3432fec65e8ed696eb1b745ac8ed717f23b746438d4716ea0c0427e8bfb09f631d431b863b0e1a14f466885b30b62464c33b85bd071a4304661849709223b9c24f917123421a42844c1b520fd2cae1298e04a34319447328b5917f23b7433e8f5f058a32f430a8f3322ca2fbc01d8b0b1c2a34548d085170bce10c47234e158cfa09d47fe8e151d522cac6ff5193860240225fdcb59190e19f476b8bf90d020a8c6a38edd21412fa67b28f4e9daf0c048608c871ebe2d6415a82bb058a0be417e86dd0e1a3b5c2988cd09daf3b5c30e863b0c6e162c69284fd1d820e3427d8cc30cfa351c69f867717d22fec8c985b30b62399469284fd1d8213ec6618d471e9e0fec8444be989fa13ec6928ec11a8e464c3404ed78b1622ac1c684fd09f6330c68f886118ba3ab445b87d918b6417c79a8e8d1d2623ac8a18e951d823b5c4e38a7b130e19f46a38a050c6a2fa469f8fc71ffe156c32586770fda1a0452e867b118232444f889db1bbe4054439849f0956319c73c8f911f5a412489c8e9b132644ac6798f891f023a8486d89cf13ce278c4fe89f92066409c60e8c4d1d5e298c6e38c411cd639cc4b98c6497671a041fd915f0ba23d9a5b6c67d09f61c346a38d2f052a399433e8df31a2a46845b18c7b16da44c25fdcbfb007e2ecc5f751938cfa0a8c7328bfb198645747a78ee10cf641f47b2849f190a302c8c980c1210231e40a1818317e631ec6b451938cfa047c092806917de00fc6f98d15030631ea59ccedd176701a45d9915e9daf19d429384fd09f63b5c6e884db0c7e330c59c84fd09f6330c766919321212ce659c8f76a1830c0464384fd09f6330c386867f1a92149c31f84db1a0a3b5c6e8867506be3b042ad8634a3273d947a74bb381822ecc8c94ed7871a19d2643c3010a623f6c33a5081a2ba420478c4fcf8a623f3a7ebc0c51fad3d7e8c286749c17107c7054b5996b2461433a509f8552427a6c7d08b0292363a7e4c5311f912dd66998e0a96b32d6433f817706022dd433a8aff17fa2bf416182b50dba3f6433e8dd91ebe3c3c2d28b6d8d0216f42988675071a3b3466885b30b62381c7e4863b16da34e48b88c8696db1a043288ff096eb2d6416182b5058a0c0417c82fd0dba) (ReplayFast.packedGroup 6 0xb5a74dcfa70a1938e61718157041238e2872c23521c92cf61c68b3c967f373477f4dc7833619f2634d0470ca233ba80ac48b028e19ea82ad0550fb2316c7448ead11722e54460867b0946405463489731f5e31147498e952102276c6e3868502221a0c59f904506023a6c1109178967f29ec34189870cfa1a142518111154e3d9433f89c705c2356459f8cf3211645cc8ca830105f20bf436e8d3f11d614d46338bb712f61a0452d898f226e447c05f89ef13e207bc2c0857d21da37fc6058fc6a32b19f4342811123292c461168b10a32b1a0c34282211ca646548ba50819d3225cc7d74dc79b8e420450286831b8e1a1473e8f88a10319ec3418685022208848ba4dc7940a1a1418086829b3f298c6cf4f898d0a394c33e50ed8972195c8764fcd853e3f32876c61721d93a6e3428e530cf945e673e91749a8719fc6a19178a0ab41542528860a05b06dc8444d439f4e350a83bc67d041e41da838c4fd20e13b1623b8ec496c719f459b819b041e010c5b18cba986b330c7f35055a0aa1f6462d517f90e6373c8bf51679e6a450a596cb2d1acd303e177900e9bcb146c29a867f05c235aa8c3c3010b3135ae6b586dd19312d96342903d16ca330a5e3cb85066a2f1c2828b9b08852cfe5808b07167d43be8778c5ea0db168c8364fc7893e12ac3484b6d96da311a70ec6810306098c70e50f185ba087472d4e999d32261c4c94e7998b639e28a0c38d2281407e28d901ea2ff21ec89d4f1996f62dfc5c184731e31337e2de8cde9e63066c3414bb38ca2147c31a4bfb8822107c85086789fd703948504ef7919a238a72ec0a103da3972800d15b2001446688c8c089ed719d433f8f6b1dee45e27d4c4ab1f5130e68478da5049e390a5ebc68109be2f645eb8c38a33343940599198a0ef19f40c290769bf337e433c4cff8d060a8c0cd8cfe9da314cc7684b118d0a0bbc6774e2d82e638b27ffcfff0cf144ae5f88d25225530461f9919099073b3463e51738cfa261c8459172a1871a142398cde9e13165c3888594a10f02f48434c978b56325a5d3ccf10b4a19fc5d38c4a9df314e477c4df9867237e275ac51f0a4645d2862cda51921353633e8bf31eaa060c6a64f1799223c5c67f514f82f2453a739ccdf0d0135d652d825314b9337606080bf19612f1e5e3850519ba35d2632c2e905ca0b7433f85272341431e228833d088d31de19f845118ed460e2ff91829c8f145422e8e46991f0dcc32c8c8e9a3b34745ff8c469d833b0486350dd9a6634b2895d00d1e91399e26f85e6a273322466f4d878d0a147c6c350d3834a434a82bd019234543365f78dcd2199354e0bb8d52a12f1a142938d869dbf1a0c0cd8f109c1b1a1416d821d176d308e34082ef043a308a59cd0bb167138668138c3d987a27ea59cc2c91be13a463428e911ad53ee683a90e29c07380c72e4b338cf23b6c6fc4be1a08e1964654867aa0db398c825906c9f3b1a0c0cf8f9c9bef16ac324860d095637da5b5cb6716d608f278fc2ef1e3d34c614c8d30a1df316c8774f3385ca3cca7c7cf8f17c219e28bad1750d09411e823865b0d01357e1c083610b560f2c72cc339094a0eba6a0cf5f1a81457e5bd915e985330a44428ead18ba218442f86bd110d3d6e36c8f5a96c32d8433c4b2f965e19f278fcf1f0d0938be33f85ab1c5d38561168e149c2f385c341518fa31e19f2796cf2d0d052d965c08b64a13f427c3414ddb894a376a7a4c5bf1e913ec61528fb09f473e8c3414e35833638d2714c2311c513de67bc8684a2c7458c33f4e9f971a3a7a886c51d221933be3428cef1cb1417e3198684a047351c8114b9f897a2e7a841c611210542ae855867e9a6f089469b4e5f9cbe1a1287ec52121f9311e62389eea0ab415482f5041a0821a12582cb0516023ed2782c53d1e092c8e1218b231c1d2d568488f7d167d37d66fa8b1f1be543d687a868516aa357c5998fb90cf2080c6a384fd09f61a0c648867d05461a1434085bd1986337a599cfb90cf2080c6a38f6f05ca13f427d8683192219f47ec82a31dfe3b74661868117f22ccc6448b391a49357e7dc886118ba3ab43ec8c5b20be22e45aa88ab1e6a19e46a382031abe23ac8a186831c3243d43428f6f0532383484288c10cf6405463390491a2231147498e9501c63b7c05f8a4b10e639e46488a7b138a19fc55286750b2225cc27e84fb12f619f44c38cc3212e26541518da71e9e3ba486d8e990d02296c33b87ed0956127c25d8cf320ae375489c82e90c72399c0ba912b04863eb486e8c65139e39cc4f48d9520b63a9c4ff8c3f1d562d248628a631d6a3c245398a6d0bfa17fc8928d8513b6430a6afc2031f7219e43418d47192219fc87a867d0546357c3404b55a1ea1a148c28674a1eb43d433d867516aa1a0427d8d27197a457287ac2031f7219e43418d471922369487a867f0cea1634100859103fa3dbc0888ebb05c23bf464182ef230a304434084fd09f619f46618ddf1eca12ac24f8b111fd63f645fd916517fe00ec2de8c7521a237145fa8def176634926f7c35b1bdd3fae0448f651baa3b747f591991e612c466ef867709723f9c77c836f162143d67dc86790406351c87a8f110cf92d567dc86790406351c788867ca1eb3ee4101859121ea19d410084fd09f62d547b782031f7219e433e917f1dfd2d5633d8b5521e2))))) (q (q (q (ReplayFast.packedGroup 6 0x463459e8d2918de42bc85d867b1f7a33d468a91a518f6310c58d8f9498d3261c8458973221d42be20f8f0909f642ba8a5cc2301ca19e45fb841f1bfe452c33a50bd8a3616848a690e305b6039433c841f1846088458a8b13162e2fdc33e8675094a0e3419c918d21522cf47e890bb097a19ec33b90bd19d633bc6348b1118de3f6c0ed8cf51f7a379c27d8b0f20de04b45f88f2702422eec5dc8c4319ba3d9c699914ea1c7039433c841f21c6292c33f8dbd13b6271447580e50cf203ac42f8c5d22fe467c5ca914310e630a47498e95083e2fdc8a6908119e63a844c3867d1f1a44bc8c48f8713ce27f4755851b0b42373c58a8b13162e44d433f80e50cf2107c5fb8c231bfe452c33a5135954e44d4180827f140a323453d8f830cee19d4252838d167a34a47ed8c6f118213ec67a8fbd234a43fc62188ab18e2318a89ac8eb01ca19e4075885f18ba45fc8cf8b952286107c8a68c23130e21cc7c6912f231227146148e931d2a4204679867d0cfe16841108a4b1b9e2c545899135097a12e433b8675071a0ce46378cf51f7a29ec8378cd51f820f6472c50e38cf62cf433a514b894a3d3c6ee8b811986133c7e75135883e039433c90a90ce93e3673c8f8d0fb644d43f64e5986c2396266ac8ab130e3e1c55384b50cf623044ed8d1119aa44b46de89e714b63d144fe8f811a16452a83ad0751f660f748714b95972a3cd475c88aa9f0f3e1c86d512f9b9e44bc6524c23984619d2652cdcf11d6329475c90171182232489dcd111c4532964558b569847107c0728679167a19ec8a6867d18461a0415184a5194a0bbc33b918d21760e3489d8221162a2c4c58b8e5f1a7a37945a78dd11cca429289dc681229a08840728679162a2c4c58b8bf7083e19d4252838d1bba44ec7a78d1b17022fc433d90bb0cee0bbc83e8d3d0cfa0a8c27d9011169e42968528cf4a29b039433c841f229a463433a514d883e1a148a68bf71986306433e853b194a2be457b8af509f63b4c7a48ea90cee0a8c6b290110ce93d267a48680a0b319e430790591ea22c345fa4c1998320e3433a4c198cfa4534342841f092a12f447580e50cf203ac42f8c5d22fe467c8848b95228630642348873194a1fb47c68dcf225e22ac5ab90490cf63444460912d1e8a25f462290d717ee330c23b90bb0cee2c545898b171862276c67a8fbd16ca2c6c1728f27188638742e384e1234a09f413b914f1ff92d9627d8a4b12fa1a1429d8aa50cfe27142678dbd16ca261c7c08d0b0d0229744c789cf1b06332c4f489e31d5e27f44fc8c3f14f62d246cf4e1d8d020a8c70e4c438cee2fcc0548ff6a29b039433c84a50ce9416e525905b1b2a409c4ff8a4f229939ce847821b1ce5342e4be89871f02263c4e78d8313d23a9c7558dbd13f93f8667a8fe11a15424e8498c4295f71a0c57d8af701c62cfa760cec10d09368e34182a919212f4e341819b1f4539566958e54969b16546a38f110cf92fb61c18bec987b19ec8b3c4b522cd432e14c90ca998b194c662505ba0b630f262bcc5f225a2e746d951078cf6441c6b850eb8b5643aa845d08b0cf9435e64b90d6a0ef316c8bf88609e4f05047ca50c18286430257ed0db192f261c4c74b0f867212945874b418cfe14b45a04ed986723b646928c9717e12e065bf8b8108ee30b257fc67d15fe2bf47939076a14b2ca464f5073897a125286cc299017e42d411e908f04360ba482086809bb7129433c82991bb539de7638e7717e5427e847909e9cef2c8473051838d0239148c18e76a27711bc7a74c5b98b644ec86c90731cf12d5e6898e2318ce34445ab4f7ba25a3dec62f4f1b8c1e3c6a72ac043088132d62528d0898433494605516d8aee45b46105161883a45827b4cc731ad531ee84481bf1a7542268448c7a9acb19f46ec8d6517dd42be5fb80e5215e19e26b5c2ef022235aa683ce7922593b6e76d8b3c968f0e1c5a34b57917e44b28b3cdff08de12427cdc67b118234444648f9a98a3314489d90d920e63e32746ce8d22cd3066738919f1d262e5460c515f9706457a86dc9ab21b5360e4d58d82a1af26ac86b4e999352360a824d0491d31311682489949f5f3ebc74c4c6791c2319a614cc2918893ab675688b6a33f3ab445c4e719d5a31127c7cf8f1ce1317e7c78c5e9ceb3e3c45a4c5b98b639d2744cc5b1d1131466288e74a24f449c3404b3f967e1a0a6f2cde50d0944e689c8684a32b46543414fcd9f9a1a0a872c0e321c9394e729868296572cac3424feb9fd61a0a66fccdf0d0943c687886849bd737ac3425183a3061a026aac0891aa93c662e28f189da316d476850d38116434a59cd08f16713ec67d886829eef16d4806859e9ad3403469f4c7989f614bc7a451679d26459a60cd1431831459e8b38c189def19ec4608d111ded3876340821b1c393e2617482dd20bd36fe176907e9eaf36ec7ab4e6d9cda36fa605c5a5071a3c226aac1c91aa937ee6fd86789bff0e3433a4e278c4640725b5c17916d6389a876c411083e3bfc33c4e6f85323b741484dbf9b7e39ba7f1cfe31a7536c65ce915b1b62361282dcd9520b5433676e90cca23f359c0608d33047d2c465888684a32b0a6406f8dc8987b271c6ca8c3ca2e719d419c904aa00b40143405179883e372258fcb1f165233d25dbc68505ba08740888bb69ad70b846b58f5f045a) (ReplayFast.packedGroup 6 0x19fc6de8987225e3a8c779867b1a2219d462b8f81139e45ec7e8903314d629b488e826f0bfa17fc6dc91251b0a44446ca4e7ba24a39ea6d3d0711986369a582cb0522b64442791cb09171e3c8a60ac6810ca219fc28f862317aa30547f791031a952ece34086510a3e2ecc6d6863d1e8e37147f14c0f8b6216cc1c68c851f8e12cc24a4ea79d9a42ca66eca5d1e15370e0908dc31eca3372792ca5b0d0227bc8148dbd1e4a3a9a5c5cb8b1b0933f681989c719f93386670868495ef22ac8878b091602422c6158af6a03721cc80d4f879d023e1c5848b011856388a683c8731a0d3dce43987d90cf2218473c8f7298d3330c8c64c2991561f6433a9137231e2e3c8778d85173a30a257bcb9d1b5d375e6d78e6a9e4744946314e69849a09441214af9949619fc4e2912f139e3a944f18ef31d2640cc67b8f0d1b723acc4f789f120523e3c2c28af918c13e167c290d6a25b22ac3ec8e79225a39a433a501ba21e2c245808b8f224a30ac888880310022e7480d9154a0db41b433a51939b2a464a7b9d12d1ee63c8a6d9cd1111d6388a795c7ed16ae3cac4018801173a406c6d94eeba03a3bac6eb4d078cf2217c6e78d069d3b43bc74e4f079dba2c8a777c38d1ddd3b2610d80bf1e52468c76481551e0d400660a8f2e9e0f055c0508f0697130d7c77c4c7f98fe38ba799c1431e6539a67348b8920013e0e2088b3c9a27106c80e4f238fb219d4791912c971b3c548198c1d1cd631044f18db914a2438c6658b1698af19ec68888c111561f6433a8c631e8a3c8e7918c5f18ae2e346c24b6da2b62c1c5b64b17989a2c5a795cf2b2276344c7b98e749cbb361462f4b4599962d125aac299017e0b947b28b54984f309c72e513ba2763caa5e1c2ff1cbb38e414c8d8d21ce3f6405f82e51aaa3b745f790d3234634ec037806b17d2055472e8cae9c8b1a0433c83f9089a39145e18e4ca00322ac7a290011cd92c4e4ed8ea513c63a4c5894f2b917e232433d8e231e562d5a83bce8920ed31ee1c5901e9d633a0c75851939d4636e47798a4f1d66298453a9192991f14bc6474e0d8a6214d47064d9d9b3a31ec7c14c879f1e36e485f8c8699ef292c67b50279496409a5a4ca4b0d0229746658b48a227273c890d12114d629b41388ea51de6278c74990331e1a3acc8908f8f14da331c2ff915f1a3a444a7e8cea322f63aac7e84b179d062c5a758ceb1198d33f65258ea51cd63bcc7058cf6a04f409c7a68d9722be33f46634ea79496278c74990331d4e3c345278eb31b723e3c4f88c610b062be68af90139f82404a8c9cf8f23253e0e8af8c609ec706647b151219d4a278c7798e931d5e40cc8904cf7949e3a9a785cea11e2a3bcc7854c8794e6464e8c98c6096932d2489051939b2e457a753ca4b204e3d346cb915f18c233f667e8eb31692332c52d51139b72365c5278f4c9fa33abc8198e831e1a2c5e6638a731d612c4e7799033162b3abc7868e8314e63184758cd971d0939fe4fc8e7e999333245384c4d989a3ac2871cc4d14c92d265a48eb0a04f2d245324e9393d227fa752c9e71d4939c67388e929d072a947414e87954a3a1a742caa51d093e3e5538e8298f72a9c743515f954e3a126f0cecd1bc142de85b867c96ff2dfc8af4e779cee19e286ccbe721b146660869198a26744cc342516d8ae645b26d1cda30d0539ce1108e729e0b0e1c78250eba1d619fa816d02d18f533166628680983f0e2460f4b478a522d1a73ace751f1d38e614e8e38a1cb04548724e7598b639d278fc5311e3d3b9e1cb84b71dcd41d614c80df055234bc6054fb99f720f5c83a4f7f94962a9c4e889e913fa40cc5a48f7f149e409c87189f8983f105c60f4b03817e319411f4b879dc236a26c1cd551b99325e64b8d82960f200c1ef8800970b2e14887501591ae405446a4b0996122c1c8454b85970a2e1c83c4b8f971a2e3c83c4b0196022c0c8454c238d060a9410d9194a1c7276c4f14d9b92e62ddc6cd8d82a1f72e748aa4f0ba0662a9c7854b9b8d063d5c84c4d139a2644ea88ad1150e0e2e6a81dc60b1acd2e6e5cd903aa22b2e6c88a4fd79fae2fca617c19b060230ba5f5cbeb21f5368e0cd8da2a297351c60550319a4a40c2897d1891f0d3e364bd8afc9853300c8454b95973a422a8cfc19b0d052bf66228afc9eb31a0c1108f5896d72dac33f4b219aee0d7c2b08556963b2c745938cf496332c645908cf498c719ec4608d1118c53176072867918ba107c33a8fcb08f2463262ec8eb01ca19e4075885f18ba45fc8cf8b95228621cc6148e931d2a107c7c6912f2092452c4e38cf3229a438c4ed8c23162a2c4c58b86750cf22c6c45582db1b9e23ac252838d231a42a459e8fd121760444889901c9fa33f4425e867b11823c9c33b8d11225a3d144be8c450cfa261c7c389e71d4e464c0378c8719ed464e8458e8113ce19dc33c83390b4a0e342528a4b17ee19f47c089cf23263aac7c1867d0cee0e3425282db04422be457b8bf718d20c0488581c71d76303c66c8cc30c4e3dd47fb82ed188613845b780ab1eb6453c7f84c699f02273c8458e8113ce281460584fb14f6330c5538c6920b53e0e67a8e651862083c2cc8aa7140a403453d8f83199e34728a5d14d21c60b6c0728679162a2c4c58b841f0b42452c85e82fd06020be413f8c8d0cfa19dc33a84a5071a)) (q (ReplayFast.packedGroup 6 0x45bc33c8fd90cea0e3477f8edd1aaa421433d4fb788de12d47db8eb70922106c6504cb38cf21a0c14c86770d0219d48b7867d071a2bec28f85ab1966194428f8fd9053202fc172819b18c208fc8478e7320be430c7cc84770a8e19ec79e8fce996732cc80184fb09fa39cc7a78f651cad3cf66aa8f3c98c3077c0ec8f749caf02fc17290ed047e44f40f190690cf545be8b78e5719c2318433d84c10d0619f41518685044219fc33a83811a121a147888edf1a8e33c2684c679094a3424235846d21aa066c6248ed89caf1a04630868322de1a1411082dd0cfe19f433a90ed070212e42d58e57094a31dc19c8d5f213632dc6d58ecd22ea396c29590471a1a0fe42268f93187631541db8bbf1c6a312272bc9c50fb23a244558ead20ee23ac7468f35228625cc7d78cf30cea19fc2d58c61070219f4341916f0d0a08848768681116621cc33c8861053239e453d8d2d1cae0ff432c8ff922ea3ad473e8f6d191e40ac5d04e5792e6296c340868504420b7433d88c11a22395c46489db1cfa388c502897b130e2be44c78f229ff342ec0888ff898c345bc6308ce10cf619d47c18d9c98c336743f6868322de271433f867d0fb219d447584a50b460e3419c8fcb1fee45cc7668c6114f63a244558ead20ee3a3479a914312e63ebc679841114b61a046e7868504420b7452588b310e634440888ca91cae276c6de8c5510be39e467b8b5711823e3425a83fd025e2e5c8ce8dc319f202dc6998f0b1a5a281462e8c8098c33e0c33d4cf790be3a2475690771d1a3cd48a189731f5e33cc7508a5b0d02292c45988731192388c4bd8f8d1e2a3aac6838f4516ee273c4f18e1b1e1a33dc7598e7f1f1e39ac6308daf22be2e748094c559dfe03b47974d9d8d0645bc34289c50cfe292c33e88ab0fb241dc4598e891d5a3cd4439867910c22f9c73c88eb1b3a3a348a18f2b199633848248c5519e625f457e90f11dbe1a12878ca0514f63c4484690f113b609246de8cdc9b3b296c8b786850d06088433c90cb1f4e19f487688730fb2218473c8be70fda271433f8a4b115641dc4598e891d5a3cd433a88eb1d1a450c795904919e6168c1c68dbd0a36458c4b9897b1f1a367481588bf18aa2ddc4e7917b23261a0432c83fd096a1a1411090ed033643145cc84492202449c8c18bf5179e2f146768e4f1aba3afc2b18c7aa3272814819898714f63c3480d91929b3b27143ec8e8911563ab483b8f3511d6450c74688b310e6218473c86791e564124679867f1b7a25cc7c68ea312f645bc342868304421fb416e8a4b0cfa19ec72b89db1e2a3aac6ce8a05033639f47ac502b817e1a1416e8111195204bc81581249b3b19fc6de86750b5625cc52d868122de1a1434182210cf2432c7d388730fb2218473c89c5149622ac33d88c118ae34440888b7713b63ad44e78f1522c6278c8198db91e1a293c7598a611e9a36745378cc919f231045838f371bad2e565ca8b76a2df19d433f916f16e6149c2088b5896e719fc33e868303362dcc10d82a322de19d420884a50b460e346ee8b81189234946488b6096e745bc33a8d1b16e52e5689b8b951cd9410e33b80a320852dce5b9916f0cea12946ff8bd50c4e377a5eac67522de1294208868116e637fc24a84b50cf61a0c11082dd0ca219fc28f867d0b463d3c5c08d451bba188c5ea8e9f1ea20ce4692910d182a31a47768dfb1ace418c21e80c11a6631fc87c8242982b08845f390c5182a432a5b9c7ed12e62dcc3408a7b0b92171c3ec8e8911563ab483b8f351ce23a5c8b78675067219fc6de8a5b138a292c45988eb082212948418fab2286261c24a8e631f5e2f6c25a84bb19e619ec4608fb91a2223247c38e231d4630a44e7917b1d562c5470d89db13c53a3e45587d90cea443c57b8b8f18063a3c8a94c2992f630a25b9d16f0cfe1a04328851f20be18e433a84a506722dcc84184110b560e348618c95092a34942a284b30a0e407c3058c84a0770ce4692904d0b6240ea645c675070e322a614c987131e30a25c5cb8b22a940ee666903b0d2145be341916f043619f415186790cfe19d428f85a3071a36d46484eeb84360a8c0cd8c90a2df1a0c33e916f1dd608846ff90ed08de12d42484eeba2de1a043418679053219fc33e867508de12d429385a3071a36d4775516f8cf219f43418299017e19fc33a867b22de0b745f382210a3e37fc088823f21da168c6da90c5200230528b7c6810cfa19d48b7908f0b8e43b489d8da70fd944ee45587d920ee22cc33c88c1119221cc4308e7911d644ec7448ead1e6a3e6c33a867b130e46244e2912f0cfe36f47388e95209233cc6888a7b14b61a04525867d18ae3e0468589cf22f625cc80d8d951c362c5488e8a6b14da39fc2ff826f04e217f46c28c6b1cf530567d3867f0a3e168c8b18b69022237fc16e90f9182a3d3c80e849f09762eca800c61f0c4e36b4800516f8cea19fc28f86790b561a04328905f0c7a18e46de89c511561f6483b88b31d123ab479a8f9b1ce23a5446088c910e6218473c88eb227641246798a7b14b6292c6b9847708e6261c8979189071a34948c0859f221a1fb47708c57181e342c7c0916f139e2c548bd8e1b13b6278a791c8ab16ee3c8c89b51259496271445587d920ee22cc7448ead1e6a3e6c7388e950cf22304464887310c239e489d904919e6) (q (ReplayFast.packedGroup 6 0xb9414c80bf1ce63b8c5f4c23f16d22fa286cccb91e5243647398fa708ee3f3a7a6ca4b22f636548198db91e1a293c7598f4d1d6137ee33e916f0d0619d468d8e07194e10447124b678cf22d9c8418675094a10445c086810672194428f8dfb1bb62dec1c48495097612cc81d8ee520c618e42bb84351c5e39342fc8bc11819376e33c916f0cea2d9c2088b810d021a0c7af8c89207a330c27d910c9bf72d9c653916f0d021a0c703867d183f0b9428f86750cf2346c33b820f08222e0425283390d063d7c101838d1f9642a48c68ff716363774839854b0a9242ec7938d2522ee41047e78c1f02f2423c21a911e96cf45bc33c867508221a0c6538e070cfa346c712c67f05ca19dc1078675094a07dc10181ff071a46347fb8b1b1c4a392c83990bb16ce37ea703cd9b0cf202fc33a85a5071a348c3408ca71c0e41c425c8c35198633a47748ee30a7a31946ed8cd1067641ac7668d0f1bc1381e3f6916f1b3619e414c8f5f0cea16941c68d23140a296c3408ca711d6302c2988a7b09fa381c89c8f4f18ca39cc5fc8f6516063ca45b48be90cfe43f48924be98cf20a6405f8fd917d23c1a6cdc675071a10446ee8b811b35329e33e86750cf611bc25a8ca70d06407433c841f1942066c659916f0cf611bc33a86831ebe12d480e841d08361a046518cb906e23302650c67b096a19d4237901d08361074341841f194e19e433e85a519420e346da8cb30cf612d433a846f203a107420d8ca1204a32f43404cb3854642826fdcf2722ed2c7e33b803b163e34525bccb7b16f20e2c6db511fa23e37ea8bbd04322ee2fca8b7d16f0d06292c33e88ab0fb241dc4598e891d5a3cd4439867511d60e3474691431966086c8768ce10cfa1a0c659867516b219f43418cb3043643b41518675071a066c7758679094a0ce462490f7177e40c25acc21b21da2d642d2821b05460e342988db519212d6633c853116b13386670867b117e276c25a88c91efa338433d84b50d0a086c151838d03363de45f190bb022e32d473786789efb28147be867910be341c6e784a5196a319c6d59049175a29ec29a89730b4a349c4bd89871896311486b898f0cee1fb48c7912d192e3a3c75289d11de6278c7bf8e931b7a33f2818c675067212942d28b811bba45cc8184cb38cea1a0c8b7867d19661a1411090ed1efa19e479287d91d1222ac75690771e6a23ac8a18e8d116621cc33a867d0d0645bc659910b1efa217c73c86791b9e2d5c82484a5140a1a1411090ed0d020e34172811119522ea44ed90470a6a169458d8ff722e63c9c4c38a7b23123e144b9897b131e33e47858b77226e2e5463191550fda04bc0998bc903e6380a792cb3d0cf53c2e52d8a4b192e3a947858ef31e4933e667c8fc11af6050c6e94f7d9fb22bee34282211ca62bec0729132a2171a141c6819b221642e433d90bb022e12d465a86791fb23b747ac4cb38cea1a0c8b7867d196608848768f7d0d0632cc110867522de19f41c6819b1d76346c67286789d7745bc659867d0d06088487686810cea0e341728677041e3aec33e916f19661a0c0cd822121da30f47ec8d551dba3d6275dc679094a125419c85a5097a12d464a904b1c6619ec76681111d76411c61690b11c9a359c0608d33047e04840bc8d3b025a39227bed1670cf614c47be8fd90b4a02fc1c682e50a62394c80190511db93df65ac8678a0a336b45ba4c2d8b92171c3138c2c996732cc804867d0d0645bc33a838d1966346c33c819b19ca423c3408531218639cc2da84771fa533967ec80bf09721a0417290ed218a12547b28eff1dba2fe45ba867b19ca4144644504f9eca0a6405f90bb08de4244827867b1efa34ea659c675071a32cc2088b3f170237746cdcc210ce92cfe33a868322de19f41c68cb30822129424a84b50cf612f433b86810336083c6aa8b3f1b36423c11182251b9a37545fb803f186e2e7c8a68c691a06387c32884e120ba0cec72290ad0b0e2f64719904b21c1366e33a867d0d0645bc65987d91d1222ac75690771e6a23ac8a18e8d11660e3420884a5092a12d446088c90cf6344471190490d0219dc59f8d071e8a25f462290d710be373c3f682e5149621cc4b98b771b360ce43288b1b1f963d3c7fb85a5170237745d790bb130e34947938af713a2276c75289e31d263aac6968d33213a3cea696c4b50cf60b9485d8f271a4a29ec6aa819b1a22230452d8681149622ac4398dfd1a5a369462e8b1517fa05dc0e28cc31de242d47878bbd23052c565f780b7024208fc0a181791f822fcc8aa8b1522b63a2c7f251838876460a59fc38d0822129424a84b50cf635540cd8fd91dba2bec59f8dd5007e387c58d80f320d132ce3f687d9115641dc47588b310e619e44308e791e5632cc4e38eb70cea1a0c1c686811626423c2988e73218611dc6db4b13940a1f6474488ab1d5a41dc79a88eb22863a348248cf310e6218473c868322de19e47ec8a5b0cea19f41c68a4b21da25cc2d2897b1f1a348c53d8eff1dba42145fc80690cf6315c8348b771eca36b44e7847319862c4c6928bbd065e412c7d94eb78d0645bc33c8fd9053202fc33b86810cea19f41c682e50336083c75b908f044a37547db867b1aaa3b746e68e0917ee00fc7b88fe10ca214c473990c3167211dc6618fcf204213847d3911b18713ade33e86770d06) (ReplayFast.packedGroup 6 0x90c7dd8124a0e71f6474488ab1d5a41dc79a88eb22863a347e18ca7116619f48b78dfb1c0e3d7c698887310c239e4842867520e6127c2558f650cee083c5e1865105460a648bc819b0a3e080c58f8c65217611dc239848f1a4a407c2d9905705d23e242ec85d7089239548b691a51d4e38aa632c2030cee083c17f901d18ca12f476450739f86329c45587d920ee22cc33e916f1d123ab44758e8d1e6a450c6fd8e071ebe34c443988611cf242146ef84770cee0a8c14c917920e6083c5e1865105fe066c28f86750b56080c58f8ec905d23e24644832f1dca418c7198d2b18fe410c8d291449f773eec12f8f00a2c317642eb916119113eee14c80bf0486415c6fac24b1be9415e05f90569d9319dc14c80bf04863b247dd508590c20a8c28f8dbd0cea16ac66588eb149622ac3ec8a0520122de4668838d1b6a1fb47958a7b2142261c840900317f642148c48c571f0a25f47c08c971c3a0e3414c80bf0a3e40f46328b0317f235dc1af82431f4e15746d68e309c3b297470e8fd11fb23af2698c675071a19f4653916f1bf6381c7e18d311c3a19d46cd84111a36066c2528339054616ac84d8ddf1c6641cc76690bb0cee083c05f8203163e410c85980ef1aa134c66cd86751a3619dc10782fb05fe066c2088eb11702129487380bf05463d7c28f86511a62428485d80ed1aae3dbc1c48b1f19123e2482b4d57a17619d4252909b20e63b340938d57028640b45978c9f20f601c401d818304a635c27e1c675071a3f0c65386790cea45bc6cd84111c0e19f45a98e1d1a36129419c85ab2136377c71990731d9a42ec88382e90cf212942088495096612ec68d867720e637741078b812106147c2d582031a4a40ec8bb85771806341463f84cf177a31a2883c677041e3c9c101917696a7329c33c867522de366c2088eb11c0e19f47e18e1d1a3637ec1c68be305ca19dc10782fb05fe19d42528411067216ac84d8ddf1c6641cc76690bb1e4e45dc0fa8dd5016e3e94066919d16a609e4883902d195e08fc05481dd18113f0e33a8e071f86381c8b78679194e366c60f867c9f870e3433a916f1ebe19e42528411170234c485d86510a3e37ec653909b1d9a3f0c6018f2705d23e2463f85d90bae431c6444fc38cea16ac33c8339094a38cc653916f1b36104468d8f5f170234c433e819b1bf60a8c2528677082241cc239820f040634948bb8fc31a564692698cddf071240f27ecc6751b36302c2d2838d0a6219e46a390031fb234c47f58f4f1ac22d52703c67f1bf619f433a86830546381c23b84731842066c5f18bfb1b8e346c1c084b90cf2125414c8d8d209d371e6538e071bf619f48b786830cea11dc2398c210cfe19dc5e18e250cf1381e6fd867d0d060a8c33a8e07070240246e38bfb1b51381e6fd867d22de1a0c151867f05ca329c33a86771c0e02fc14c8fd9184e302c7a78d2f1eca2dd476e4e078cf238946cd4dfb9bf619d48b786810d06381c79489c505f60bfc7af8a5b194e34443ec8e8911563ab483b8f3511d6450c7468a4b116636f465c88c1130e42044648cf31c4646248978b6708ee11cc8c086770fda342c33a838d1bf645bc5b3847308ee349480f85b323021fb479489c50fb23a244558ead20ee23ac7468f35228642046798dbd130e329c68888b30d021a0c65c88c11192388c8978ea31ebe296c5258339094a420c53d8e631f72276c78a8eab1d5e3a0c6638e851b2e29cc7868e1b13c6273c4b98c289a1721847b98f451f02342c4e7917b13b6278c70d8f0d1d6629ec6de88731d0644746638e7f1d0a39ac6cb8b0514e629ac5368d791afe09b48ac8f3722213f0e23b8fc31dda32248864b678cea261c3ec8e8911563ab483b8f3511d6450c79489c5194e3444459916f0d021a0c6fd8cb911822324711912f23123a348408cf31b7a19441c68b671ebe292c4398d731e9e29ec2e384a5171221843f68e7918ae3e0468589cf22f6406c6ca8e1b223a39fc4ed8e6aa03719d425288610cfa22ac3ec897320352e265c48b869e5337ec8b786810d062d9c33e8e07194e149c3418f5f1e52423c73990c3208211dc2a391811f9e19dc5fb8d829e5319d41c681fb040607dc1728683053202fc0cd8f29047e2da40ee81e320d23d946e48ddf08ee11cc6a591811a762c6458f8b1d04fe3842707cf65094a383a6e4cf650d060bec17f86751a360ce407686771b92083c14f838d1bbe398c6a58145205a446483f4cb99ebe11bc75890fd083a40f2712c6751a3610447124dfba2de1a0c5b3867f1fb20b9414c80bf1c0e329c33a8dfb19722fdc20e8d61040607ec77290711a5619dc67a8d5520423b746e690cd17de3f14794823f01863fea65ccdfb16ce45bc34086831c0e3d7c653867d19722fa433a838d03fe07ec10181f70b4a19fc5a186810d060b9486c8675071a194425e84b90cee35546d6848f08ee330c6448fcf09c23fc468c826f04e23b348bb8c7ca1b33ca486c84731ce52d0e5a1900b09f63dda5f4c5c9218536b61728299017e39cc6d68be89d6311bc25a901c997337ec33f82e516ce45bc34086831c0e329c33e867508361c0465c838d21b22d0c2da8fd317f211dc7584b438d021a0c33f82e521b207fc0fd820303ee194414c80bf033619dc6aa8eb108ee330c6448fcf09c23e9c7f8823f168609ec58f91169d63)))) (q (q (ReplayFast.packedGroup 6 0x2c7c7eb4c7da19e31f26a9c67b0d0634dc14c80bf0cee057c33e80430cfe271c1728d531f36067c6ec8d6122a201c40348b351e663c9c6f48b6b1ced3e6e33e88c111561fb44308c51116623244c38e891d5a3bdc7cd8bdb1f0e19ec6888e2312f6263c7388e971f5e3e143418299055229ec7a0867702be010c68a91a5164a3f5c8148b9d18a63dec631918f139e3bca739c6791ce6106481a8675094a0ce48b786770cf6057c33e80430d063d5c33f82e51702083c603822302ee447c1c6843909292e0633a838d170237746104e73a06a19e48b7867b0cfa1a0c6dd8e731c4b45bc33e8e25213139ce33e8679055219d42528339071a169460585311a8e400c7778e730822466a6a0d16f0cfa3504765c68301be329a6a0d0350cf619dc6ff86750cf2129419c811105ba45bc33e80430d060aa47af82211a6e36ec7ce867f18e635041768c311a0210647678b8108e618a4812819b1d9632ec64a8c4916e20a5c8448ecd1ba637e2680c6830552340484c914aa06b45bc81a8dfb01be1a0a6fdc675071a40d434182991bf645bc33e846f017e19dc33a8c311f7a12f424b80fd1c1d3ef633e80bf0cee010c7de8fd10d060a6433b8b631bbe3b1c7074fd18d0639cc83a4ef394963a8c7798a5b0d023f447a68b851afd37ee33e903522de1a0c06f86751bf62f9c847907497cf45bc33e90350d06037c2378ca70d02194c84a4dfb84064262746ce0f1e9d329e3418f5f1ca540d633c90350ce932fe33d846f0cf612d465f4e719d5a39c28b7d16f194e1a1474686751bf6339c3414dfb9bf61a0a673c4b907023a3416e8ce7060219e46468c0b1a7e2f9c865867f09f614cc5b481771fce344c77090bb0cf612547b2908716a93a3636e86829bf737ec3f68677194e1a143ec8e8911563ab483b8f3511d6450c746916f149619f4459867505460c045028c0b0b4a0e3453d8d4709f613f44c3908117f644f433d88c11a222edc1778111119214d46b7907d1c46461c84591891cca16c42d98f851c1636f4897867d0fb23a244558ead20ee23ac7468f35228642041518d4717f645bc6538685060213ec33a84fd227a19ec68888b311822324711898723123e145db8a05149621cc80c81d913b63a648658ea11e2a19e442f8d071de640cc6e78f45204e293c4b98db91d1e437a897c9c5225e3a8c7798f130cea0c046058d4717f60b748c68be71bea468a8c6c3010cea302c27e84fb071a19e419c84a5231a42a46558c8b09662f448798c211666368472683fb199e184421b906d17d6345a789cf131691382e33e87d91d1222ac756907711d63a3479a91430cea45bc6538685060242046fd82a31816351c5fd84fb09fa44f433d8d11116623044648e23130e46247c2867702220bbc83e8bb714f628143f68a4b10e619fc4e39019225e276c4e78ea513c63bcc7499033204e293c6dc8e0b13de311c73581d7160a432c42f4d179a2e399a6fdc6831bf634443f68677194e1a143ec8e8911563ab483b8f3511d6450c746916f0cfa22cc439867506020bf417c8a0518160e3453d84fb09fa261c8408f471a4e23044648e2323123e1484d867d0fb23a244558ead20ee23ac7468f35228619d48b78ca70d0a0c048408dfb1a2222cc6058f471a4e23044648e23130e46247c284fd09f6351c53d838d0b4a281417c82fd02221fb433b82dd13b6406488989c718da31bc2d890b105322f9c8658b6903c60764797913119323d948168d3b025a04a401d8de9228e345459380a904fe3fdc730509b8cfe271463685b121622f9c8658b692136218473c8c571f02276c889509b817e19d41c6811105ba129484d8ff7233a3b348168d3b1e5e00ec05480f301de384a858c675071a1694340867906721044252909b22e642a46458bd121e612cc5998da11c9a18445f590b0a227296c3408a4b225e444a80cc8ab0fb241dc45988c91c4625cc6144f478fb23a244558ead20ee23ac7468f35228619d48b78ca70d0a0c04840898714f60e3450282f905fa37ec0888d1114b61a043f6867705ba292c33e88b310e6377c7b284a5210e19e443080bf05322f9c8658f471cf240645b481451b1e3cac5918bf31f6a4624832915b18c63e144608d9912fa3e044ed89d1192e44826fdc681194e1a148b786750cf632f468983010d05344e25a8c0b1842349c6894ca7994e37ec10d8682994f1a0c33a838d0cfa329c3ec8e8911563ab483b8f3511d6450c7468fc3116645bc6fd8e071ebe34c443988611cf24214151829922f241cc6d4847708e64602839c6751bf619f41518fc3053222ac3ec9077116645bc7448ead11d63a3479a9143194e381c7af8d3110e6218473c908522f241cc52e8ccb1496276c6de8eb1118223246d990490cee2f0c4e28cf31d421fb462b897d15fa3c547558eaf1f02273c4f18e1b1e1a29cc7438cc71d0a29ec6cb50738cea45bc45587d920ee22cc33e8e891d5a23ac7468f352286329c6fd8e071ebe3f0c698887310c239e484282a3053245e4758819b017e147c328907307023dbc1c483850cee322481e820f1f1242ec58f82431cd2468c1248ed6a0e719446fd867d05463f0c14c88ab0fb241dc459916f1d123ab44758e8d1e6a450c6538e071ebe34c443988611cf242148bc82fb05fe066c05f851f20e612e46d48495217611dc7b291611f12) (q (ReplayFast.packedGroup 6 0x19fc69082e1045a3a446778535208e169433c84a50c1e0ce47ff8f9f19622f7c5fa83f11ec2335c6928ba30ad534865c7868322de1a0433a85a50cf212941c6860f067232c45f085cf1a41322e33a8679094a322c790517b8d0234d452d8a7b22f6321c4ed89e2990f40cc7518c1d1d5e321a645c6790c1e19d419c8c8b182e32c25c7d16f0cf2183c33a8339094a2e3c33f851f09b616ac31f8bb10a0a2f742089058971f1a0c5c78ecf1c2a1a046ff916f0b7a19d42d286511a4319d433c84a50c1e0ce42088d209d9f19ec23786750cf212941c68dde9e971a0452d8d351e952e3e6cd86789a432f5c596516fa2de19f46908b8f0d0a3b3c10e86750d06308c83a4ecf9d9e45bc33e86791b761a0a8c7c98712e631444bd898f0fda22ac3ec918f18ce2e7462f4b8fa2de348433a8ecf171e19f46118fda971f19f433c8dbb0d05319e45587d918b622cc46489730cfa19d4633913718be2e3c5c54fdb8a4e3f6c6a386830436385a767c67d1d9e45bc6038d211db619fa603cd211d9e45bc33a8c071a423b3c33f916f0cea38a47ce4c078cf2301c33e4e2988321a143418e2901d63da459e867a9f3b19d48b7867d1a4219fc7678685043a0ab43418f9d180e34fc2528d6d1f0534fe33b8d3f1a6634bc6054ecfa2de34847678cbb0cea33fc20f8d1b1d9e45bc33a86771f2e2bfa67fc6751a423b3c33e86830436129467f8e0d0d0602dc7d291090cf5383668d8e0c9977308c33c4e0d8d063d7c7678e0d22de3484611867d007a066c33f8be3055a19d433b820f1baa32ec58f8b290cf630dc25e8e249d9f3484341821b0cea45bc33e8d9b20ea19e2706ce0d0cfe348433e916f0cea3b3c8498ee71726301a773c67522de19f46908685070219e43418f9d1db635bc5db867b1dce44a42358b7d1ad1424e8b7867d1a4219fc7068ecf0d0a087417290931a6634fc8d1868297273b6c33f4c078d0a087483a86829a7f3b6c33a867906720e042d28bcb225219ec5db85351a7d3b6e342868306023e72894d1291db53b3e690916f1d9e308c33a8e0d1a3619e2767d0091c1b3834767916f0cee348433a8c23180e12f40af8e250cf5301e7068ecf15fe1a12712c6850cf212942378ce895ff19d48b78d21184619e4252867d0d0619dc1078aff00860e34712841f180e2e4a712d16f1a42308c33c8e2516a12e4e5c9867a9c1b19d48b78ecf0d0a19f46908e0d1b3619e2706c683043641d2767c68322de348433f8ecf0cfa087433a8f9d060241d433c916f0cfa348433f86771d9e3e7433a84a5071a3e0c85d8dde9f070c0433e8c0b1a8e16941c682fd05f20ab47c1867b05de3834067815f1c0216648168fdc9f3b38a410e8f9d22653b3e33e86751ebe38a410e8f9d1ed219ec1c6846f1d9e3402899c21d226631cc7b14d219a421a147968e730cea339c3414d218cfa45bc6908f2d0d063d7c3408bed0336427c33a90951ce5348633a8d21208a39ca5f6c6751ce6346c33c4d219a4219d47398bed0d0219f48b786831d96066c84f90958ca2425486184771fa534868048e7297db3cb433a8e730d0219f48b786790d0619441c08bed1a4219ec6ee82a90cfe0b940fb8b1b1fa616d429881ff03f6392c5fc8ed1214605dc5ad804120453cb6739867d22de19d479690bb21321a14088867b070212dc7ea901d0cf2038472950999e5a42ec739867d22de19d45f6838121313cb6739867d22de19d47968ba70cfe2e6c6464f2d8cea39cc1c08bed0cfa45bc84c847308ee3f4e2da85311fa542663418ecf21312e9e3428683217208846758ba7039a072c6a38f2c98cf261c6338f43231d314645587ed18a222cc46486770fb240547118c67180a30ac8ad8c5e9ce739cc3428ff7233e0c04341519f9fee39cc342916f233e19e433e8c2f0d05467e7fb867d233e19f47fb8e7322de3c5c5cd867e9e2f19d42528685071a1a0c1108f169fef19f47fb89db1cca39cc34287ed22de1f6474488ab1ce23ab433a89730d06088483a867910be3f2c62888b31e6a3a5c33e86830d0a088483a86791b76271c2528a7b071a1694502898711d6450c8408cf318162f942cc84fb201a14cc20a8d1f1db62f4433d88c11bf2344446485011c4626744bd914922253fde33a838d140a39cc342916f0cfa19dc02187ed130e1f6474488ab1ce23ab44b9868314f60aa411090750cf2217c2528dbb18a23fdc33f89c71e6a3a5c4759143210233cc6058d471fe6469478b82f905fa36248908b9d1cea388c4bd898f13b6444c8c78c5f117e057c86751218cfa19d43418e730d0a45bc1c6822120ea19e42528dbb0cfe302c6a38f1705f219dc7f980430552469417e8d89138e25cc3ec8e89115639c475687ed10be314479a8e970d0223ac8a1908119e6261c5ed88b30b4a45cc53d8a0514b6292c8aa8e8113b644844e79137131e25ec71188c91f06230278bc68305521a147ce8f171f4632b4830501598a222cc3ec86751192388c63390151cb939ce8b78e73206a037c34150359ce645bc33b90350cf6057c33e80430d060aa469b8d41041e46540cd8b63044637545854d419ce61a0c14c867d22de0aa405f8d4112e619dc81a867b02be010c34087d90cea28141c685a51862366c4758d530a4e351480191a11a2a46947cd8e8d164a27147638d3b0a9640dc63e4b0b9616) (ReplayFast.packedGroup 6 0x230433a8301071a281417e82f91ebe2e3c8b7867f138e33cc4ed8c0b130e351c5848bdb1d023a9487e907711662324711897b131e44dc4e789e322d240cc60e916b171e3cc4341867506020e347af8c0b09f613f46b484b9083644fa8b5c6770fda36548b58a5b054635ac17790e70a6a31cc6e8803f1cca327c6f9902d1aea38128b5ca7b22d6351c341867b054635ac8738feb18e545ae85f86811d6634d48b54d958fb241dc45988c91c4625ec4c79137139e19d46dc8d9516da3a7287ecf310d0619d41808b8f0dba41d2693cf310d060c0433a8d2721fa344a5c1cb830a4a4092693c67f1e621a0c33a8301071a2e3c6058d27096a344c77183710a6637848484d959b2a38628b4d1691d252c26170899b133a2c245808fed205a13fc7df505593b63a9289fd13f20aa1252798cf311fea2e3c76f867c9e6319f43418f311fea30bc5c74f318d0608843408f311fea31d45c78683033643146488ef5201e2f8433a916f0d02136c2d5851b22c616d483884b90702419c82a8f5d1e7e2f2c76a835f2322172c6a150678d0243f476a9066a01f3fd463a90b90d0531d677a8f310cea45bc31f868120e231e463a4ef59dea08843414ef58cfa19fc77a8ff5201e1a048b78efd0b7a411c3418b8f0cea3cc41c0819b19220a7c5e584b917ae358c5d58de317e9358e33a838105c2403c6b18e39232e038c8cc812b1eca320c8984e3983363bf471c916f1926071c33a85a5201e0b845ff8f5d1e063d947669165226238b46df82071ee9324e5fa836b0b6a14c463c9071186a324c7624ef58cfe3fd477e8f310d0219ec2378ef49e631a0c7fa8f31033619f2798cb8f1e621a0c06f8f58a0cf1a041fe85ab09b6419c8939005083e43745e34f318d0608845c78ff50d063cc48ba8e7d1eb13cc68b78f310cea19fc28f90eb1d9a16ac26d863f1a0a2d045d88df70d0216f44e286770d063fd45c789730ca236f45eb8573130e328c68888eb13b63cd411a82331baa0b1c63c8c751c42313a79ac7d91d1222ac7388ead20ee3cd474b91431f5e33cc7508bdb21d21a04328916f0b7a22cc33e88730fda34d452d8675192243145e58d8520f236447408f2b1e2a25ec4c79137139e278c70d8c1d1d5e318c25a83fd19f6449a651c6810ca216f433d8ca3198a11bc1fe855f0c2e43146c58e4119c60adc244913098c7364453d86811a6a296c45588c118c6443c7358e7f217e29cc79c8f4b14a2304c6538f2f01da2182798cff50d0642e45c78ff51e621a0c33b8dff0cea1694298867d16c62cdc71b8db51b46010c5e982a916be37548b3815f1615459e340916f18f2459a798cff50cee19f410781c70cea1a0479885a522de19442de8bd71bfe1a0c5c78e3905c214c463c8cbf046a08cc7ba8dd5040e43d46aa8d4f1dba2fdc869803f1c3e3f346618c751fc20cec7a78f6522ca46946d282a717962dfc83f8bf1226237bc766915717e943d68b38680997f1a048b78c790a6219d47fa86770cfa083c0e38f310b4a19442de8bd71bfe1a0c5c78e39192243141538bcb053e32fc340867d1e624314807916f18f214c433b820f038e19d42d286510b7a2f5c6ff82e109fa43d46618c75040a2dfc1038d25197a37bc83f82eb17ea44c434783351d9a37840ae8d5b19360f7c6e54cbf8b3e16cc2d88cbf1aaa3004298859f0b6216cc63c8335222a3f2423984771de13f267e48f4f0c6e45c47238fc698032fd46008e2708ee330c7708bf7065e3b948258d2b1eca45c46ac8e3b1fe2306c75490e5193a40e47aa8e9a9c4f1a0463c85310ca216f46ff8fc91e9e37bc5bf91711dc22fc471d8e2708763b92662c6810b7a19ec65f8cc509a22f347ef4e478c12391a65fc681197a3b8465f4ff59fea19d41c685a5171e304433f851b169930463418ff5171e19d42d2838d18220b8474881cb15f619f2608c53116993fd67fa8c11208a19d27facff50cfe33ac5c74c11982234444758ff50fb23a244558ead22fe19fc4e2905311823bdc8a18683140a22ac3ec8e891b7a19f46dd867d0fb23a244558e7112e631647d78cf30fda1a0c8b78f8d22f6273c8c791731851414e8b7917f0cfe136c4e287ed182234447fa86830cea16945c789730a3636f433e898722c6088483a905312f6263c87d505391d645bc45587d910e641dc82988b310c239e479550fb92e625ec3ec8e89115639c44758c59140a45bc756907720a63cd48a18faf1f1a33cc8bd89cf226e43ec85b517f9fea33ac5c74dbb9c4631444648861116636ec8bf4ceb8d0633ac0e58afb0cf945ce6dd8860a0a712d433a838d0b4a32d42088d2720a645ca608c6810cf619d465e8d12a2e712d433a838d0b4a0ce43078cb5094a45cc6088d271aba3d848318bf4a32311341f98411232130462268c109feb45bc33a8ff50d0216f42d2838d1a46302c29884fd19a2400c63a85b30b6218dc34090d11956377a7fad16f0cea1a0432885a5071a14c480185bd0c6a18dc66885b10b66377c5eb8fc722e21824723861517ea2dfc6f78c20a2cf19ec65e8ee122cd32ae30a8fc69bc719dc2da8de2979736948684b8f8d0645bc5c783010cf2183c33a83390b4a0e345e584a522e632ac7cf8ff517ea135c5c88ba51bbd2e4633c84a50b4a183c19c8b911df52e3e33a8679094a1a0c5c7916f0b4a0e347e591731916))) (q (ReplayFast.packedGroup 5 0x1a0447591431f5e40244608d9b10c231444c38bdb1f0a463c4bd8c9720aa33447d48f4f093e3e4453d8a5d0fda344450289c7139e45a44f182e51b6a40cc86091551b2936de6db90971e32271c68e8c6b1b62273c5c68c5318ae443a610c6751b261a14873847708e63082873cd93207e19f433a8d931b82364c873868119be439c838819b0cea0e346c98685186244aa6e0c6850b4a19fc2938dc11a920d7c31f838d165619fc1c68d4906be11cc692904d0b4a149c6e084db1f5242ac2ac8ed319863b846c08609181d2cae84b8ded09fa156c826512b8d0a11dc2398d250d0216f47d4838d0b4a14c489586511656167c197841d1dca18dc6078d2b0c1218542f485091c86145c81750e79f3e41c433d819b0546439c6aa8be2a0e319d46c9867720e21a1429885b5214613ec6618c350d0a19dc2da84b9071a3be41b78cd319d13e7e33a8d930d0a3ea41c685a50cf23e7c19c84a51f96183c8c884111afa2f7c7d08b2d09ae335c5c8850508ee2e8c2878eef0976333432590aca0071a14298900319bd37ae3428527200637aa7d4c63b0c1a3ea25f1cbe31fd62fba6bec60f09a235f260ec7151bd9370633f863f1b8140ce8198c1d217e2c5a6dacdb51f61364e33e8d93230a36f26c9cd931b7a39446c98dbd1fd219d45c18d931b7a3fa48a086750b561a0c18082990442066c85c8eff1bfa39f48c5838d1ed6147487f4e519ca219e25c1c38d1e3a43fc2338b82a28319ec6de91410ce946168c286749b27364c6de8675071a19d42d28f0909fa13ec87f4d938d0619fc33a8dbd09460e346c990b8a28312d48a04dbd8cfa276c6de8d27118241d4798868311d633cc1808675208a1fb44b9867b1a2222ac3ec9077116623247118c29071a31b42d98e650cee302c27d84fd1a8e261c8b78df705fa0be45c789cf13a22714584910f1e8a43bc7b98d6b100612947e586811a72377c2a58bd121e63c6a6dec7d91d1222ac73889731e621a0c4758c591d5a349c77b91431f5e33cc180898717b619ec68888c120ea41dc45988c91c463e146de897b0cea41143f68c29192e3a8c1c68c6d1cca19dc6058d470a3645bc26d85a5140a0bf417c8f5f14f62e3c78a9033183a278c6dc8eb314b6297415182ef1ad634d483e89c522c631347c78cc7176e457c6b78d97211629cc8718a51188239ac8878f4521de3dcc8ad8b07094a46446a68e3e9ad70b8433d90c105460bbc873907d1ad607340ed8b2f205a44c2759cdb9217e3acc7c78cc722be365c5a28a72a0eb3cc434183010cea1b7483a8b8e99e71f6474488ab1ce225cc798868311d631647568d271dee450c7d7867b1a22) (q (ReplayFast.packedGroup 4 0x32d433c82a31dd2428263cc68118f232f48ae4e898cea16943ec8e89115639c4756916f21ce42ec4b981111a2223ac342903f19be31647d485311e9e230477b8a5d183a261c252849f2286193c3258bdb10c23ebc7d68c5b219222cc4648e2312f6263c89b8e9920aa302c27e8d8714f6271c4e791691a8e28146688b450ab6276c4f891229a8f19d487381110cfa45bc85d8cdf0d02302c34182a31a8e04346e08f4f094a19e40878be29817439c8b781110cea19f485d8f4f1b82129433c8cdf0d0204340878c0b0d063b0c1518be29b0f1a142d5851f0c7e136c6c38c1d070a2c8260ec685183a37c2873d0e70d052d165a29032a1cf439c8b78d930d0a19d41c684691e39439e33a8d9321ce2de46c9867521ce352481f8e9696f31a1432084690b4a14c45bc8ec119a237b42b28f049a930e342d286850cfe35247c58deb06be17146924e978cfa276c4b987d91d1222ac7388ead1dee3a5c6c986851f3e41c48738675071a14c42d29003184219ec3408f1f11d6450c7d790091182366c4308c51130e2f6c7c2918f12f6325c82a907d14f61fb45bc8a051b6e19d48738d930d0a16942988cd118420e346f78f910c7e2d1c2b28dec9f2325cc3ec8e89115639c47568ef71d2e364c3428f9f20e2439c33a838d0a6216948018c210cf6) (ReplayFast.packedGroup 1 0x33a838d22de128c87390bb1bbd45be8b790e7217619d4744867b18f2439c33a916f1d1219ec81f84b50d0619f484690bb071a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008806000080080000000000000000020004010000420000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008806000080080000000000000000020004010000420000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008806000080080000000000000000020004010000420000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 58, 76, 86, 101, 175, 187, 205, 206, 215, 219, 234, 250] 0x400040008806000080080000000000000000020004010000420000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)

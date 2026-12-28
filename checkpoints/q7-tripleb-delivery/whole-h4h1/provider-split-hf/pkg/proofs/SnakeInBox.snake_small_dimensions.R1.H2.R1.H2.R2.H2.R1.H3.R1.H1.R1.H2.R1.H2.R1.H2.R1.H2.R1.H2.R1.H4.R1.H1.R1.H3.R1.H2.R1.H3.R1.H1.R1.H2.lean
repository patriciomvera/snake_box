import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b21642a849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x20220438841) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde13c1780f)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2dc59837)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xea19431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224447889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2d452895)) (.fork (leaf 0xf617c2d81b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ca38c52865)) (.fork (leaf 0x15224444809) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x6604c)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x115195) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc4c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4780f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744d81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6388f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c631461883)) (.fork (leaf 0xea1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc558a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45288d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17626c4581b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11620c05803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842f851) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea39462865)) (.fork (leaf 0x1922a444809) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1a233c48851)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda19426845)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346584b)) (.fork (leaf 0xf21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e470881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb255d2b8)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf61742d853) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e63ac71863)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba16c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19626c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc588af) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5589b)) (.fork (leaf 0x10aa13) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224446889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233448851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1da3ac668cb)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2d44a835)) (.fork (leaf 0xf616c2981b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3b472865)) (.fork (leaf 0x15226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x6a054)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x133836))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f45688d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822e45a839)) (.fork (leaf 0xbe16c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10c145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xf617c2d853) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc54839)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe15c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10d19b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023045f8b1)) (.fork (leaf 0xda1a432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644a889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3946686d)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61dc39853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2e45b837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda19431825) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45a839)) (.fork (leaf 0xbe15c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744681d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x10f18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x20238460881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043e841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1762dc59833)) (.fork (leaf 0xf617c2e85b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12622c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ba344668cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d857) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1161a5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16e2cc53837)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224447889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1a233c668cb)) (leaf 0x1e22c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xb614c2581b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x6704e)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f4568a5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f22e45b839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x120810))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1de3ac578ab)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6784f)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16625449883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635469853)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21e434867) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe16c2984b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d2394718a5)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2c45688d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da394668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d875) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c436869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e2744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e460881)) (.fork (leaf 0x17e27c4781f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d639471863)) (.fork (leaf 0x2022043f841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb2d5e2ba)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62dc59893)) (.fork (leaf 0xf61742d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x4f01e)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1131ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21742d84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1942a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c45782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842f859) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10317b) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2f45a835)) (.fork (leaf 0xf616c2581b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da39462865)) (.fork (leaf 0x19226444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6d05a)) (.fork (leaf 0x14227c48821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e434839) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc678af)) (.fork (leaf 0x16625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc7c881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb1d5c2b6)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xbe16c2981b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea39471865)) (.fork (leaf 0x13224444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2d857) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa33462845)) (.fork (leaf 0xde19c31827) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11419b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1da3ac568ab)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3945686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c668cb)) (.fork (leaf 0xf21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43d85d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0xe21a433865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86a197c2230e621d9c395432d87d20f9410d432b83722c2a194c889111a2c9a193c94912860872191c4770b190c3e4d8830e862f0e2c1c68216861f26d410e4305822a045c10d42eb927a2c4a16ec37d06f6085a16dc341068e086a16ccfb91f91095612a8e0e85af095470642d584aa382a169c2551c110b4612a8e06846308c469442cf8462349a166c2311a490b2e1188d22857308c469042338466346a15bc2331a310ace1198d16855f08cc68a42ad8466344a11ac23519fd0aa611a8cfc852b08d467d4291846a33e2147c23519ed0a360058cee8517092464c42898492325a143c24919290a161248c928507056463b42438486319a140c24318c909161228c588497091462b42399892092c11c8c3a84ff092c61b427d886a2c5a13dc2a911a62c6213bcac90d16206213ac45d020d09be4b98b1708a21062136cb0b0f862ed43e0426b807203aa133c383042d0996589854104b30b1c1994095812a085a12ace0300023812123c1b516150906589804306760174085423f820e00b4086423b9402280c10c423796220c6402c8320846b33cc1118cf48467343c688816f82de1d2c586416f82de2c2a118cd1d044e347a080ccdf19ba2d7465940f981f23322005c00b19b23324118800b047a092466c810119123264655800b0492056466c810119b632fc6608cb3194e325c12a8c86846332745ad8c9e8203332463f8b4f1901002e12c81010492326c11e8c8d048e31f41218c6d046a08cc11b823b047e08c40058fc71f8a2ff2005c00b181508c61188c18847f08fc611423b847630c211bc237188108ce1198c50846b090462f4101849208f40ac8243048a32bc6588c9d193e32646448c8b18fe31e46338c59020208e411a8c39187630d4614815b184d04066248c4302010966124823d02b2330c6628cb3049a32ac64c8c8b04ab31dc6378b4718e109366598c9d16ae327a125c24b184a087c613424b846a30a2124cc8f044a324211ec159048e31ea0acc249049608f411c8235189631346228c39187630d46148159184d092e1228c5a8493090c6344247848e09141208c5c848f090c635424598a6000c62a424398c208846314241846608f46274233846e08cc61f4237847608dc617423b847e08ec610423f847e09047e28fc317f509060058c08847f08c460b423d846608e461e4233846e08cc6164237847608dc60f423b847608f47e18fc117f108f60058c06847708c460a4239846608d46154233846e08cc60e4237846e08e47e08fbf17ed08e60058c04846f08c460942358466306c11a82371f7a3eec5f942378016300211ac231181d08ce11982351f7e3ef45fa42358016300a119cc1104632c0c606400b95fe2ffa004c0091752002a117c009174e002a116c009174a002a115c0091746002a114c0091736002a003c00916ea002a002c005166e001a113c005166a001a112c0051666001a001c0051662001a000c001165e000a111c001165a000a110c0011656000a10fc0011652000a10ecb0516022c8a10dcb0315fe2c8210ccb01160a2c7a10bcaff16062c72101c00b15fa0022100c00b15f600220ffc00b15f200220fec00b15ee00220fdcaf3001507d6578800a83e32ba400541e395c6002a0f0ca930015076e548800a83b32a2c00541d793e2002a0eac8e9000d072647380068383238400341b39176000a0d6c8b9000506ae45b8002835322c400141a5915a002a0d1c75b000d06863ac800683371d5c00341998eaa001a0cbc753000d06563a8800683271ca4001418b8e46000a0c4c71f0005061e35b8006830b1ac400341838d5e001a0c0c6a9000d05fe33d800282fb19e4001417b8cea000a0bcc673000505de338800282eb19b400341738cce001a0b8c665000d05b6331800682d7198400341678c4e000a0b2c62500050586311800282bb1884001415b8c3a000a0acc61b0005055e00386190009055600386170009053600386150009052e00386130009051e003861100090516003860f0009050e001860d00010506001860b000104fe0018609000104f60018607000104ee0018605000104e60018603000104de2eb8008826b175400441338ab60022090c46b0011047e234800881ff0b7400240fd85b6001207dc2d90009039e16b800481c30b5400240df85a6001206ec2cf00090366166800481af0b2c00240d58522000205ec28f000102ee146800081730a2c00040b78512000205ac285001102ce1418008816309fc00440af84fa0022056c27b001102ae0c580048153062400240a7830a0012052c183000902860c08004813f05fc002409b82fa001204cc17b000902560a2800081230504000408982760002041c1390001020609b800080ef02f4002407581760012039c0b9000901c605b800480db02d4002406b81660012034c0b10009019e057800480cb02b4002406381560012030c0750001017e036800480bb01ac002405b80d2001202cc0670009015e032800480ab018c002402f80c20012016c05d000900ae02d8004805300bc000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x32740638c9e8c372c3c4348bd110d90bfe17b82ff042d186606880cf042d185e21c83a08c2b35743e78d5e8c270dac19683a887270e4c58c4611937e271c593460f80ba086a306ca4f17ca291a2e2c5c5188d0ffe1ff8f8c8c170ffc7c54287850e334a2d9c5b318e506d60da8c828b8f0bb417882e30b8e291a304cb15119a274c4c8460792322c42302ca5714be0caa301cf670aa63da2300c21116c208522ffc54d0a762c922fecb15086610e458888cd13310d2673b83491cf117ee6d588471b5917de76389b71d9117d66d5884b1b5917c6588831901be0c6a2f7cde9049a379a2f6ce77129639e22f5c9c1164d108e4188b0c88332c5c20c8b550845179e58d8a3d156117960758b5301d1176644f88668baf0b1c26d45d596220c761908b390639020e0418081048d174e52d85668b3b0c9c2ce821c837b06f458545d182d22c3444c8b0a8b9f0dac20f45cd883e2e1420c452996260b8c22a85288b9729f40298a468b8f29f4589439996320a8427184c6867303cc59c80ee851b2c64152859509850a2655a896916290a0e47b8631122d09ce3b3876f04310936587827311462c2a124c399163508f619c8b12846b1df43bf8218846715442914231843e18a20acc77b0ee608620a9c1531611044658888ef14b2247a07cc10b169a044207bca5913f614da069ce7706b239e2005c5c70b9608c411982431a1a08d414482830016056411e824919de33746788c9d049a03dc64e8cdd01a631ba07bcc77191603e464e8cdd18fe03da07ccc99190e325c6568cbf01f23352141c283194e0a340808cba85130a340808289197e335c0058cf08b97169469b45c79a723522154c5a51a69090e15485c7050e335c12182891981171e676828719a233246758cdf16be3372143c243197a32ec12682458472328a121c239050632a211cc2870b8e172c12182450b8a08e22e5c5b318e9171e0da8c848b8b310c0288c448b8737d40038df68b7f38bc0028e308b7b38f42de8e3d1c7e0bc458b45bd962216f471e8b1705fa38fa2decb1311e638fa231cefd08c63bea298cb090a622c647ae8a6f1ebd14c67ae84a71ebd0ffe1ff8f8909823e1a1ffcb1907fe3e242988f8687ff0ffc58d45b59f5208bc7d5428b9f6200247d94289850632b414581b5047a3222141c2890b6a16cc14145b5836a321a2d9cc6f011a31c22d2cd2b161e1e0469645a19c460b2471041b99b5609746d641b598fe028c640409b961606d404d81b88b3b231c48f4599939e2734593458790862104193457b80020ba414d82928acf293c5f38a488ac31af431686288abb23bc52c8a4c86cf0d9c4a58b108ab73d042768f4286d30da41af821a8ab33b1c76483eb13922c522a4cb1b155e2fac55b426786fe099a2a2c06300ce083a29cc07700e2083a29bca4917a62942298c5990a5f130458c452996260b6c10d804306f103761ea80dd07b5148e16384d08a2727dc4fc82188a1f1e6c58444fd91de2c5c2198b1089f72c4c22e84f980960cca26ec76d161d1306563859d163512fe182803701d912f64428b0881b3036410d44bb81de220458444b9860a086c01b80f480a723ec47e821880a3014c0288b0a896f138c272821a8967257c4b2821c8963264458a44af943a2c62256c9c513960872255ca5911ea2922254c20f1686084a253c52f14c62c42252c7b91615128e1638b1289430afc271849f89b62d9426a442786de109a029c0530caa2c4a24ecb0f0eca20244344485961e220424243ff9f0e3e241ff8acb162902be2a080ae87172c3c440838a89371f045d887be89332c3c44d880110d9125e4408868892b23d45008a48890b2c3c3af86bf113e21aa19bc337162512066b18d76815f0b1c19f40ad815a02bc105447f93322c521e5c451162d0cae56b83ca837f2c2c0df8b65065511c61d5891888df1ccc395446d9ee208ac7b943eb9d8e0fac764446b86de1612234cad715b60eaa233ce9b1d5d11963b18a7d11de292a22fcf0704523c2222bca7d14a510fe7c9843e889f2c5c1c08418889720ec586422d845a3e7221fc22d1f35105620a8b148733162c5b68580836706cc1cc443b9612220421f42ab855610ea21fc76b032d10ee4688b18832f2c243cd81970f3110d63b58a4e88631aec33f44278b2a161220dc41b162d10762cd8586882b0e8c5bd83a4882729f4525440f8f921f02206c7c90f9a2c9a201c22b0805102e7a084e71e85100e29084df0a72157a200cb090f461eac3cd43ff9f0e16a47c443fd9622245c5f18914845b3e5c1168f9887cf2984477876b14950f46405880904310f36588894714d224621e5cadb164d0f26403880504310f1e5c9841a877f1d8c5878881113e1afc43543bd82fe08621dcca4b0ed62c3a1c5c75f07150ede3b18a52837f06fc58543b5961a20ec5ec88328763106458b43ab928a251c593435d86ba2c421d0c41d162d0e6e584879917961e5a1ccc18b04310e5e2638b7b09910e561b58420872723345618a1c87232c3c3b5886e871f135c5c084d887172004437438794c21d8c1beca7d06f723bc525437996260cec5bf833686770cec589437790022c6a1b8c4551625054e0a9873f16310b9e58488810ed60b9a1b6c58516350d7647683439182245a173cb090c6e29843cc42e185ce0b8410b43319632130c26580a709c6) (ReplayFast.packedGroup 6 0xc0418182168e3f27f44ff821884f709ec4678b108e3b3b5476b83eb1d763a74753471b961e1d7c43d86228e3313842d884da8e2f3c8c79b47159e463cca166cf171de60b32358cecd1dbd1abe7518ebc8d5b3a8c75b46ab9cfa3a4a354c2811ccd1a9e7288e668b87394473645bd8b8616f2352cdb11b8d1a8e6d88dcc897f12fc6cd469d9b0a366a2f7cd851b4111b62368d768bd334fc6ab428f851e35422e2cd3f1aa116fe2da86b11dc116d62d086af1d9d16862d086ad1d7116862d086ab1d49168616886a91d290b4614985ef1cfd0a4e14085bf1cd10a062d0828105260b4470c45a18b42394a140c5b305021a9c6ef45b38b4a1a946e445a58a621a8c6d94531897e1a746ce44bf897e17146c344bf88da16d46bc446d857216946b242b9851e0ae46a9428f855a0a3c6a042e1803a006c06284be8063003c006821f00960b8401842cf961e1dd444f86c710cd08be446822f139e29c45688aee84f32a2454341e784f2079a0e9c5e903a508e611c82ce849708e4666824b0b663392156c239055a14c466743ff88da0ffa359c6b307fd1ade23686b68e271acc35b47119e7e3d3a386cf3d1e9d1c1e79f8f4c8e0b3cf47a647039e3a3cba380cf1d1e591bfe77582d48dfb3b1476d46fb9d863b6a379cec51db11bc67618ed88ddf3a6c75846ed9ce63a22373ce751d111b967398e8a8dc739d474546d58596397212acdd304a91b4e6ea82548d9b369c6de46c99b5236fa35dcd7f1b21002e0058d6e859f33341564239859e08e465242cf994232e2145cfa105150ade7cf828a85533e847d2427f9f3e3e92063c0c71ab1002e063800b1ab5090e13f8d42818f1aec15482cf056e031c1218d0a8d7709fc6a346b984fe3512145cfa3051508b67ca822c87ff3e141ff46b79f060ffa305cf810c151ad67bf860a88db3d6c23646b39eb211b2190cf570641118e7aa832085af3d4c16b42d59df20b52169cef705a5117e77a845f08c63c0222fc45f1e191ac676586af9d6a1ab675086ab9d221aa673d85ef9cca16fe2d08e4e8597387c16542b39c3a0aca157ce1b055d16f670b82928b430b442de85bf1c2a168471245bf8b7e38ca2dec5bd1c8109566f282548523378c14842859bc20a122e1cddd05010b4635382d10b86376c2f78dea8b87170c6fc46a79b8a1a966d786a39b321a766c185c59aea16d66b085a59a9e0ae61478d3c855b338c125428f8b66169415c82ad1a0a338414745a58b4a34ba2d9cccb0a63328465a41b5986a06d216ccc3303690a2e16c828b0b6a3eba145c28b1f6d0b6616c85310b6a3eb2298c28b1f6911b62368f6f0a623d92236c46d1ef10c861908f6d0a623d8a190c46d1eed0b5e16b8f6b0a623d8216bc46d1ee90b5616a84631e090b5622f8f1085a70b4c2318f0285a7117c78742cd859a118c77f42cd88be3c2a165c2cb059a168471642cd8b7e38ea165c5bd1c910ace15982cb0b4238aa165c5bf1c710ace2de8e46855f0abc15985a11c510ace2df8e36855f16f4722429385260abc2d08e26855f16fc71a42938b7a390a12ac255052617bc6f942938b863802148c2d7052217bc6f842918b8637fa142c2d5050a17bc6f742858b8637f2140c2d3050217bc6f642818b8637ea13fc27f059a031c68482b284ff1694699424b84960b2c15782911a0d092e2d28d30836b0a140da85b30502092c13f85c4846f3bc413e8eee81b300045888321046e036414942898b2e16ac2d3828886e323e44778371076117ae7638ec90ab217aa2fec42f0bf919fe11086810cfd1a5e58b838508a2173203cc22100fe01e21bdca6106f517e62dd85d68ac3159c52785531625109e2138b1a8a8f087c2b044a394fe29f425184da88df088c2374453845226fc4f94431844210c21dcc5e307710f761ed8b8107b900262a3800908a617842fc43d980ca01d41ec458987be2d341ec4585963616245ca8584872f0e5c58c469590d62c3a05fc225017d1a463de8b0a8d1f1f0c58545818b022c6a2c5c58b16351a3641c8b0c8cfb20d4586467b906e2c3233cc833161919de3df8b0a8ceb1f0458546738f422c221cfc39f162919c600088bc8cdf08ac54a45f3845e17ca210c421162d107e20f8b168cdb21b4587466b90d22c3a334c2250d71199e4cb8b148ccb264c58a466380020a4a330c9951629197e11489f28cbb247c588465b923a2c4232cc9411625195e49f8b128987130c58c4149844605221cec39d16290e8e1d18b14874f0e9c58a4473845211ca1d2c3a516291956110807886330c645884653843e00c20ddc1bb16150b7e00282de8997132c58c44c7898e2c62262c4c5163113262648b18831b089c0c6455f8456157a0dbc1b7161501be001806e8ca3088c3954335866a2c4a325c32116210c7e18f8b1086370c6c58846438f3e2c2231fc799161118f65128b188c77245c5884639845e2bba315c91b16210cf619e8b1286670ccc5894629956e2c6a313c00915e918965578b1a8c4721bc587462195722c6a30fcab5163518765588b1a8b07160c58d44ef844219fa274c86b161d0a564338b0e850f00242fc424589d213bc592403980722c4431c8b08818f0a540638ce719be337408e40cd819a2c5a063c61d050e031c1228cb919420a140da85b30502092c2e2827f18662cec61a461d850e32cc65b8245018f))) (q (ReplayFast.packedGroup 6 0x22de1568846916b1b1c3b486490e810e7658a808b073a169c5c7839e9167166c1cf48b1844e08723dbcb17072a2e2c2e746ff854e2c42359c27b106e19c223fcb1508fe1992301c6030d6508de11b86fe859b1edc11b82cc85af180c16b445f846e117a35cc79b0d7116f63d585bc85031e6c3d581b5050239b2157c7ab055d16963cd81b50b4a3732159c7ab05651b563d586d484871e6c12140c78f36031a149c79b0f5606d414946a9836a1e6c3d586a8897f1e6c0da84be8a631e6c0da85308b4306d43d5879b0b410b460da879b0f560b44749428f836a1e6c14745b38f3606d42d948af836a1e6c2d28dc688db1e6c0da846c85731e6c0da82b8855b1e6c0da82ac82031e6c0da81008d77002c35d47138c061c4a1ffc60307fd1ade30186b68643180c19044638c06118a381c7b70e051c063db870085a708dc16942d5846e3bb416a48ad8f6e3c62455c7b71e35229e36086c304310aae4eb863884f709ec1558b14914b1b04361823a91472c3c167889f0eee0864362829491432c6410d84b7054613122ecc5d9161d216e58c821b096e0a8426246bd8d7a1dec317485790b6215c10e4895858e0f52449c66517b61982446c96f12e20862445c0e10435221e219803501d522166d5825b1b590fde400839087df0fbc1fb8b2490ff0ba41778216873b2c5404585a7073921e658d880115ba1892438c75b10cf200458645cf962e10bc2e745cd8b9a2c5a387ccdf0e1e337211ccb151d3e0fac11c4499961e2004587849911362f34433468f9616227c347486f9e963cc479a486d961218b4435c88b0c7d21a60da879b0572120423686151a99219616d82bd0679218e045808d096121860768b4301e1217658784e90c461b1c1e84859869239ac7258e54872b2c5c217839490a308b435a843f10a920de47688f104311e8653087a08f772c5c17687b988660f1e1e383a080171e6c69c885100151ede78984931e291e6e68081531a05180e3018b131ed21e6c41b47ab8f6e2c543d587bb162108de11b87b9162121567d3828a90a3090c06347718ee22c52031c06500c603ba427c6470e81212e30a8d3a90930b1c3d4c54109a100fe01f80330ca51d5651a8a33043915562aa85431495011e3d481cd008e06fa20ac4150eaa086a2c4c2bf07ca1622423ccdf023a3372422c17702b6086241fc2c7089a0f7a0e4cb1503922c423d3c7a7162d20ee58d8add0c3d20e656e85c907bd11fe5db847e807b00cc01e8652904b150c28f44318d3610c20cccb111632066452c8173104920de53e8b0a906b29b441848339622298c3034831894e2c62417c29d0585070630381c10c750b0e1618662812712dc1c7407b812601ea416cb1705f220ae22684188f8f2c2c3e387470d1d20a658587c70e8e09b232dcb11064e196a412cb11064e0874464865c904705bc1364131826219721a7c34f043520863e3821c903b3cd47a248179aba07346af481582c613941c748139b5621346d6424b8c2a35342e242399d4e3aec76841018472040412542d9807218dc07541b585b200e40da48119caa39aa406cd5d0fca357a1ecc88b04ed015607780eb07b2015410d47f981de01540754415962a021c1f4841487f73b1c1fd8ec88fef13545bf84d88fe33c9479a42b1962a09ec57f82b08fd329845844251810a094430047e78b9216ec30f444b9b0236220cdcb0b161a1d1c33a819b08951f8e2cb858c8fc325243c4472d84e61cb23e4cdab10a236b2256cec7095a3b223e1c187030619820cac67b032a108a3e0ca611491061623f81850961066658c89f5119a29640cc47bf8aaa2c2a3dec2fb05ea085a232ca6108c91eee70882ab1c251ee677783031de11ede708827b1c251e6627087988f6b2334513472d8e5a19420e4c8c70cba072423f465b843a16744638131975e196a088cb11119a0442095ccdf19ba04ac098821a8f5f194410c47ad858a127a0e5c1cb0abd0c3e10e830f11b226b20bacebf1da905b60ba816d0d1d01ee03d86548f5738441538e128f4f10bc20d41718c7e05c432147a394ae297c59347a184e629223cfcf291e723d223cec45508311e6e7b385551ed11e6626f8b248f2f210c10e4795962e107c5c4841a8ec31d743b082188f1f36246cf4789962218d43bf478594c2181a3c0cb090eff2984315c60717b618aa3bcc6310431066625781990c7905ce5888a59119a18ec0b9865c8ee30c3c10e88c70ccd160e2cd85828eaf2c4431b8a6b0c7516ae44087568a5f16ac297476f92ae254c593476d8192032c10b42a784f60a9c58a47678192032c393474f84321d3c118475b8b761724312475989a20f540b780a307691d5e3af88728eab2c5415183e5074d1d4e14a8bcd0cd91d460ef81dd060118be31782308e9f1dd43b882188e9b114406284248e972c2c53b87cd0d211d0e3b4876504311d0631882308e7f11ec23c8216892728142498b1a8e7727d42dd8248863f1ddc53e8a4686370c6c5bc831e8d271dac439459d8b3a2c4233fc6930cfd12362468475090e2c64562861c8983166c260861c8e731dac52d8a528e5f0bb406587208e570b14331472991362c32393c491091e085a392c08b073d16a63b58a610acd130626085a91631174e3b585d28e472c6c56189f50c391c8601a81910ca5110636284ee860711044e98b148603) (q (ReplayFast.packedGroup 6 0x3c92146cb1908ee0a3250fc32d0b120f6c04b821a850b1f5c14242cb8fae0b2a2dec7d70b790a463eb82908da71f5c36942558fae0952149c7d705251aa63eb86a885a31f5c16848b19162086a50ecb190e7e12dc1cb4a1b8eee227c3484a1794fa05645294a1581a201243294a13858e17e405084d0941b05bc3a488e7161501a61ef806907a928162dd85c90c5127ee31b8b0893e720dc31549f183be0e2404e807893df2c640a884e5099121567538ec10dfa0d8c3828713045a215421f86b508c63d2479c88e912be3b5438e89ed8bee3aca225cdb9121617ec22549eb93f2174a4f4c3810b15279e02780f893cb0fec25689e3800612da31acb11064e167431a862a93b7169c10649d989ea13dc10d4941961619144a047eb9aba1fac6af49599cee256473c48e189ee23822c9c5930be5034e73b8e7901a60d3a339c673175e190a4ebc87711062c9a3e5c6450f961a424eac0050439238627a88e0939301ac49947a98f5215043d7c0a109b51d7609d813f0eba1ccc3a487ae938f27fc23749c38a8215824dfcb13067a2cfc11e49bd9e4a20724dcce77096639e24d9cb130aa2013c19949af822a24ca4d5c9ab0ca126b62a98503149d26ae0b787491616154426849a992ee1892253c4a71632296c58447d79bb2098c6eb40c78fae031c4d38d54818f031c6b549a79aba357c6a68b691a95268e74789771d1918be361862e8f5f1c7c3d749a18bc60dd43d3499f8eee23ca260c4c10b4e26764fa8b189333109421b8429164922f6584887b1179265e36286c704312656589804f08aa0cca277c68309dd264e5288bcf148d26461198551058e263e5ce84d2931b00b402d81b68cc31984449827d84fa2c42349c89b0d7e1a4a4c4c6bf10e5261649289819da23b4c2fb8eb30d590ede53e83b692ef0e1458b4547827a09cc2a3493b9b56095c6d643a5962a0e945a483a6915b2b0c31048ab91360a52364c6c91b463652417cb19158a12ba310cb1b0c3a2f6431047db8d8a1b1c11d4703819a19aa380c93b163108de11b870285ab0b5438142af85aa1c02142c285055d1f5e0638d6c8e0722ac38145bf91563caa22fc45f1d9a3b92165c2cd0f5606d43cd85be85670acc3d582cb1cbd1efe1598e5a8dff0acc72c445f88be22b2169cee905a51ace1f58b15095a1f6c3eb85ea8aa7154c5898a830f7d19c60a18a0100a61acc37f86708e77124c39d437385ea0dcc41742a792d20a9a392cb150b4e1c921fbc3f7161d1fce53e8b13058e154c2684721962e113417184208883149c2538b090ed6159a17bc7f30d0a1102179c2f30e410a0e1418b1085870bdc16146bd91ee1af218ec31d162124164a7836912b222c22adcf411e86156c482489391262c52315c62b162115ee23c837f058a15ea3a9c753161d0c6e18d8b108bd31ae42f4483f86d620fa4a8cb19094e25420e0ca61038125d64668a590c7525ce296852b164925b6564861e92cf2b7430f44898912122c10b49658fea18724b1cac3163516ae44c88010b5525864668b1085871224161495f9dce0b4a4aec04d0ca5256e01a80f092ab08ec312495189be132a3f7c7ef163520ee5888a610c6e18ea3f7c96915921fbc41d493d92d224f24a6c96916351af632386bc92831f2c33b493f95a218e249ec23b054d24ee26284cb02a6129c31f42a795921fbc1534757919a1d5a49cc10d167a043a49bc5130a6d0d8e11b870086a70d4c1b18b249267021419c49299da224964568ee308bd248e48e829480e735740e78d5e80e301c403b821080d701ac039821090431f2c410491f913621ca48ec7ff0ffa086248dc021003e04aa437cf1f1e4a3cec3888713045a215421f86b510de118a107c06b041d12f658784bd09d313a45eb866a86c739dc1ab8e7886a739e473b835306c6246658985ed16210d9e73b8b8d1cf10d5e1b3835716251ac635882cc922f1174027810e922b2c3c3af88990c45083e039820e922703ec29c821a91e72c3c14a8bc10c450bf633d8bc90cf90bc617e82f1162623cc58849118f3204a409784b6921f03ec10d406d841a01b4109490d961a36542fd8d9f1b6921ae584863710d522de2a184d717022392429ccb3116d1e7e23188ab0f3d16362cd858c8beb36ac6d685f510a62c9a18cc0350631091608c811b048a0c12485cdbb1b2a367a0b6c607038205b410e4909962608f45be8336920f1224395462d8c5a08c2409c8130f920872482c4f31649215e6d588571b5923fe02c805d01d123e604e865491db0304061821691d73b9c79c82d311d322ac79448e78a861342472c54309b104260838b5302110a9e56e8aba84f70a9c13d8b1091c70a8c10d48df827a04e446f8b0e91c31d54001821a91bf21ec3a1866a91bb000c1fa821a91b7010c08748d982d2134246bc03710c10c7607080fb063923565628aba837b2c2c0dd8b3d0379234e1aa8b2491a32984529439b80720e6a02bc057005606ea38dcb0f049a219c3a943bd806e086a11fcb0f11321c6a0d5c10b00ca041a06ec8c9047e037410d416582ca06ac1de48cf9cc22c4c7408e830bda393435348c9822a025c08648c581d601ac07640a5841a029410844d582de1352461c11902362c9245fc0ff043522f6584873d14b618fa45dcf310e0a1c4c1168f391e92118c35a843f10a922e6039806b0415) (ReplayFast.packedGroup 6 0x196632c8ab30bd52e163118bc30cd52b2e7418aca97031afc44d8b4a96ff09343114b7d963608ec4b243df892611dc4b24187830e266a02fc05f07bd2dee58b836b16ef10ac21047b98f722c5a155ca5d111e0aaa305c07707ad10fe1ff82d7045a182c154843f05150e2622e838896eb14bc2ca84b096e71ef433148ab90fa229c335469b932e22aa17bc69b05ed2dc611380d296df17ec6cb4a3b88a228ea515c45114552db62df8f3892a7033422885cc919f39dc4a98e788faf39dc73c89590fad0d9e5658367119d2dae7358b388d07274434184b113362e5c41f4b6991de0bc44158b1296cf033414a4b639632167c27084c496c315e42b2820c96bf167c4614b5d819a0a52594c45116512d6e7638ec907e20fe459249a3963616ec4d14b59825a24425abca01079210c411d4b5389aa12925a8c23b02b218325a7cdcf05212d367a089d91e852d2e3f6887d0cd92d2644c891d11e52d1e2288420968b08d42898a4e80bf01a402f890e967f359c55c4b3d94962fbc5234b3b8a260564527472b90fe1caa456cb1b13ea22b21c4c389165111ae2cd846a96733a0456547fb96362b243fd861c966f021410547b985c61ee259ac5c509012cce045861296630bc43314b2f83ba077c10b4663962e0e04415457583ba15d43314b2d819201ea415c82b162d0bc61788b1696570d0416f4b29813a0f52319c9d10c652c8e40088f291f3186447c4b218902362a58fc4810d3922c67638ec907f622c258ec2d714c7182c21f46ab94c61aaa482c6a7120a1aaa4e5ce571cd522c64e588b0960f39547688e6b160b3aec581ce8115963a9a3eecac30fb91c3e466870e960328d400288129563362c5584aff89962c344cfcb0f1132267a558cd95121a367c5584afd9e6a3a9c7928afb9d7624a257ccac315752bde6e582848cab12046c58d9e80fb01f432a48bf87be01a445f4af588c62142331c1df0ae20b0410b45af8b462c92160c2c10cc504d62d7813507bd16ce2d985bc819f033c04e81068c670c9c31948299616226441443c7878e2c5a579c8cd158606123aacf410eaa3d0a1f7c26107dd2bc658b80c50f752bbe4fa87388f971f2c58547ab9d523aec4c087ab1da12bb604b893885e7012406182f28463265c10c864904612bae3b588d08cff1b1433f4ae984d2042a018c03500612b462658294959f2b445678b2690c714bc43146a98d520a4c3558ae78692392a2f9c4370be52b9635386aa92cb2c6c564896495c72c3c40089148b432c3c3b587f50cd506d60da85a11d6617dc3584149829e052256fcabd0c3d1dbe73b876f1cf12b661c084330e99234647788d08d272004349469f900a19463a48650898f131c58c44ef8ffe1a7c277417982f2086256ac32110a12b3603a821a95130fec10d83f59d8e0fd476448dd9d8e3b241fd88dd095910c634184308fbb233425847d58faa1f7410e4a359b56096c6d649a3870209222c1cb1b06ea160a319c62b0c66167242ac22504390ec613383b0908300cc42048038d521aaa32ccec707e23b22175cb1305d62ecc32c47d7929e08723d5c3eb1d391ad635a843e85a30b4458b479b8a5e2b0c26145b5870220b2166ca8910a90b2e4d18a3510060b2a0dac9a3146a200c3eb82cd0f5606d43cd85b51dbd21be544886e91772a2445d4869900628d443446ab93461aaa140c803146a1f5c14045a5946a200c2d246ef93461bba233c9a308cd1aa651a88030d5112fe51a8803097d14c651a88030a6116864d18803146a1f5c2d0428f946a0a3a2d9ca35100616ca457ca35100622ba236ca35100611b215cca350571040651a81008903200c24046bb90061aea005c803001635fc6c9422d951208b221fca89087d2b2e4d18e96958f200c6be4ab9900635ea55bc9a31d312ad629785970c39115e3bb8a5913ea23bc22b411f823e2c92420c03b0ca51e5e420879685a3114422742939006268c51a82930d562a2c168485195121adc42847298e520a523aac9d9044a1d52559c00716492ac66db8d810d392abe015833e8dbb1b7431d4aa794b61dac524482f8e6a20ba54ac803146a34e42364a9384a62c92351c6a305092a464048a0313512a3e58d8ac512c9276e0a789da837f29644fa8a4881ff03fc055821a80b700b402d81be951b01d402e890e88b7116c1434a8b9cc20d9c7314a899f1e17247c8490b9b4a242a543c4b70356111c22c879889670c9c2598b130a820be4163844d06792a0e0b785c90fed29fe530843484b7096c12b821a900735c46b984cb961e200c58644c789962d842634a6d86062c42510cf351da22882533cb17086628fa3cfced50f3d29964748f38863310f418c4a638d4e1a9635285bc94ab2c5c2108b8b083d0e7621e839c94a32c5c22a80c5074128fe58b8455147703142104853946a332442382b8855b28d41568852946b32740668c9e94631bfc737479f92be1e7a516cb17085e28ae062841e8fc723d447b821888fb11f42f183810fc51c3e58c8a590c790ab615681010e1e3322514c08d0116199246cc727058e23624e2c77d0ca111ce58b844508520e821b0c12506c211ca1cecb15054a0e721cccb1905420e645b084ca91630fd44e288b0944b2c6410d82a30661238e471832d043612dc16f43699cee0da473c4a23850a36d46e549059cee241473c4a21924a)))) (q (q (ReplayFast.packedGroup 6 0x12620f2c9d10c6e0ff2094c039129618aa05ccb1b158617ca01fcb0d141a00fc05c40d79102301205ccb1717aa22b458c82c70a961c6440a804f0a961174163833f01ae0c140628c090182245c05c809707862f7410d8849108205a4133406d88ba0c14062891713ce0e5404b824d043623cc311805904c603b45b880f2807f2c5c1638bd516362c34400889b131228342a5844d018a22b458c8815007e0a84219872f17ee062413187b90e4224cc2f085dd04ce049c094816900d900fe5ea8b0d1636200450688ad163203140c48bd30932098c44188770fb600fa036c79909ad00fe22683950a9620541638bd516362c34400827b10f218842a48ab50eb62af456d88490942136c0b484b516ce02e41c1826705622f7401f82b50436079c0f2806c96cf0b1c2a584db162220542268421117e10e40228265075623bc0984a0d961a152c58b844d141a2d9c02780d71817013c58b844d12ee152c40a82c70e320cfc604c04f162e113441580c5060a17842ee8443122e2ba404b835504352d9e5ea8b1b162e11344bb8b0d1002226c5b384210866152c5888a6117aa2c6c586880117d625bc58b8a0d102a226c226896912ee09ec5b384210312126434d84390fb60b1c2a58a0509b626ac45f8791008a0ff4132498991022622506cbd516362c5c4bb897117d620042a58b19058e271c4468a6713e726545888a6b0c62071c4f949c7938e27fc5028a0c980f2c64535873313fe0e4a4b3cb1b1002259a602c8a70cd5300e0e2821a866f011419b44af9632296c4fa84ae97ff273c5ff44f3825204bc10d44ed89e613b4592496d96361fd44b64b05924a2c147684c018eda10825ffcabf0c712ff6053820a97f72dfc0834bf991021afc34a4bf784360b6c022833e903b3cc4205881c97bb06445ee40a9814202a40de413182622c425fac76b0c851ec60b787b1048d2fce43d862297df34e41254a138b76284a5f4c9d717af224431148e582c6239233cc6790cfa2f5c586407983be01e25f2c08501e51e7658b82f90f392f8e48e869a88b716e422d4be184c62204075424b8bd22cfc1258ab897ab2f5458b475d9632054425480ab099105260c781dd02d2052206fc5bb0eb9035e06b80df067d2f7e01f8216887f058c27287f684733acc11c871d124a0b4c21f4909808a0d1c4844bdd831e085a5edcb110c6e29843f1863a97ab0be42f186628e5f013439741c7809e11544ca894b067d070e0e181c704352f4e3fa887b03112f464bb882a831319ac5e1862282cf059c0c4888c8dcb398458986ed0dca39dc73c89591cde253c37f88130e5736d414846dd93a21b721b6c72b042d081e2498a4683ef081c0fb836c818704041568cc9018632ca5cdc6ff1735093e127818c95e71afc5794bb9855a2ee25e7c17f02b6144a5e5c97112de08d45e54bcd80e2086a221c42908862952429ccb310a52f2e5548a46978f3a143774bc59d3a1ab25e0c6a50bf621ba5dfcb1b08ee16ec1b64bbb90de12fc5dd4bbd8bda39325ddc5fb0d492ee62f48b3e92c3258431d4bb785ea0b025dacb131cc217b45724bb385da2b625d8c0050f2d196658b8429088e107a1fccec907f219625d7c0d3044a26e25d6c4290f312eae0a284ac8d7b332435e8cb2864b39dc069832500d12ea621987208c672c444778632974f2c4c731834916d52e9622887b6974711440628a548be71c7c310428b8b4617ca116c22d05152dbe04b810e8d471a8c5b782848c9b19343174b71811a1822340c9b50d02224a55bced105a524363df8e6e8fa72dc44dc40c181822ada15bc7ed0f2e206213fc27f056d1f464868af68b071f443e98b26883b160c5d0841c973f21fc20d4b9d820217125cdce6f17273a1456345818702160220ec375083916062dd858090af2ce456589590d4e215c3524af59c9623624c2c6af13092ade04e810e95273b0476a48e1808212da46cc5c316722b2c2f68e630d4d21be6c08d950b79163e2d6858f0b0913be36084ee900b36ac6d681b915251f567a088e11e851c466ae87d51abd16fe2df886f1e72102c7a4871115e9113e58b844d089d1d76009800f11b11ca606684cb0e511a4e44086928da7050c402875c85671b4c159425584aa0aca36ac6d30da90aa612a86d4845b08b4154427f845a09fa377cab70ddd2e0655b8eac958f2adc75540c7818e2b1a148cdd105212ae66b48ab8966710bc5994b738702254a34dc69b161d18ce3198b1096932d245874b4b96e62c5a568c76b15a112ee13184ba968f2d1c58b408f811e2c5a515ca2b162d1f763ee8b1488d711ac58d4af396962c3a548caf31629286e5488b1a86330c6458849a193422c5a4f8ca1b1615151e09c85468ce3050433841e5899607924d6cb93162d030e5c08b0e8063030c01848b5818227c223cc4a713590dce23c83728f5723c445a42398f5608e207fc07701fd2ba64618ae916492e6611a87e314952e5e0a98b86888b11142104b4786ea10bc3ca48af860a042a047c381168d01f6047807c8b7b22bc2de4b9385c610cc5338b91972a294233dc0a30cf52e3e3f68872971b2c5c1c08a2a8b4b36d435142858b4a0a125c3cb1914b22334257488f93a22974447493f890217ba447c88f127d2ace08e80f8887f23a47928f391e6a3d247a28463087d037646480dd01f2086c04e803b042d) (q (ReplayFast.packedGroup 6 0x25c411a8801018a29542198b110d36062450189c50f2218ac5308b0881631e6c32b8305043624e401e80410146027407c8217049a1eb42e48422800f14545f58b1712ee25bc4b882351002031452a84331622234c58984fd0872110c2f085dd116e13b43cc80070cae1a6c5018817140a02c44738a5d14720b2423482ea81632fac58b89690a2a200450288e7058a0b2440b8adb15ae22dc2ee85e112ee25bc4b88235018a110c4698b1314aa10e421984fd162213dc2768799000e146c50b8a5314e62c243ad8469065611c4318888d044606f405880b5048e18f406e490782de20043cd8305043624e402080a301f20934311842315ae2b6c4eb8b088f231e4458446578f36048a31ec05113ba195a276cb11162e25dc40080c508862fac2f085dd163227d40888a59119a205c31e84ed000e2c243ad846889ef2fac0b18815116e2c6427b89f50e1d0a5e14b8906922f22fc25b899d1409234e0048b0891830ab435c8d55167e2ac242ecb1712ee0314219851e90a33d242318850902f178c2a447b994b629221fcc3f91d8d102622883010812027449c46a38a621a8a3cdc11515d916f66cb85bc8eb3085c1808a148eaf3324423828e8e5f392c5da46f99aba357c58486151616205c601465381461be40834609900218922dfc9fd10cd152e3ab8b168a4b1cfc24f452186ea26a2091c4b70f32010413481230215147e58b845114a9142e6598cc9108e21ba240cf310b7d11ce58684cb12290a1615686b91aaa2cfc2e28481156236041428d948253006400d801d0a51002600482f9162d01b65888a6b12c1002603684750c122c6c004887b025216821a5c4b705870af426d428b8e862f4a094cb0d162e03343048b1b001221ec03681290c122c6c004887b0d8a2f0c145896f0e862172145c7db12c904a6094804f08aa25b42e4843f09420c14085824d07ed01162268045009a099c45f400980122c5a129c15109ca13120d6cb1b158628320c7c23b15d500263048b1b0012063c38d845500da064406288c913ce045c027854b08ea0b1c25b88150e32136c19f83050b820d3446141918a4a1774130828a831f00243048b1b09322c32004c06d08ea002205cc6370a1d002605c800883172c444e88637031623040c7418b8d8222043a188a7031618fa0c7c1ad0c7500fe1a5880480131dac3048b1b161a200422a804f019a01b401f854b02521c8c0c78191019a1154027806d0a961484292850708e60b1c38c8ae904e200220c8c51f098e17742f084df09c61394270824515d227f449c842904c62204031821b06a20b1c19f40098b8200220c7c455009e03340c8818f0a36142c26384df09c613942708305021609a41388267133104a622a804f00da152c5e888d30bba178421482c718161c6419f834d15d102e63048b1b0172200458640b98d7e2f0c0668609163601b401f8b0d0e5e281c32980b9070604a205cc54b00da18245038b0d0ca603342268443105a17742f08b7f058e1b1436380b904a6281c5b882c3070604a2161c06d0c12281c2a58b71089a2c3440a86c50d8e02e401f8b7f105a0b0c16380cd1636141c3ed84c70c3a21c43cd83d5117e053c5b3425397862c6c01f87db0252141c1c8887100fe131c13187590c02094c3cc472f9622149c21985d50fb60e442a482630b922b7421f82db089a0b1c436434b869606e2329c6091636152c530875b00da2c343628bc30d8e033401f897712de2f444468beb12d20b0c3a1885d0446245c2268815084210e416386091636271c43b803f0fb6141c2a48a05098e2b5c56d88bf135601143c8847104c904a601f87b9058e11342a58a61019a182458d87db10e221240b48217009a1cbc132833f0ca623bc0944b7f961a2c6c3ed887896e301b43048b0d140e1b143638b1b007e152c4bb896f17a222345f589690e86088c2268815058e271c16382c3019a141c3ed84c7140a0f5445f8b6780c22f7a506c71f0c39281e0c78191089a099c28d841886b32c5c2f1879c869f0d641a7407d842e2cbc476807c8e6f1cdc15b49fd809e27ce5bf810a88e32c4447784708f6309343d8497f91362e3a4b3c89b1002262248bc4330eda1c82245cf43140e122a036cb190c1201b458b8b0d086622b4469c977147d21b6031893300ea0f5a3dcc37f176d0ac61a082b08d07119c3784609962e178c33141e784e20a1a036cb19162223342a587b910da2c6c5618c0703ce013c22e8b0d10020b1c19f8b170bba1784062839500da25c44f9888c80db259c310861f092627f42e484db0f52091407e806d122e279c3a180970e361a0c10d817700b2182443041e791a621b458c8b0d163612640f386c70171234e588886d1636301c4b7899709322c32436c7b90bc62c5a0dccdab1b5a06e451a825306a2234a3dcc82b0cc62c644bb88ad16191d6e4418bfe8eaf1db420d45f390f61cf432142b185760cf2125c24304962cfc15682b11aa9122e7a18755141605c2242c97f130604c21fecb1113a21d5c588430d8d7e32ca05dc86d043100fe01f82f9162d00fe58b854b009e00fc2498bd5163611d458c8ac307fa2c34310897708ba02ec163848b067e1864186872087fb2c6c58c8ac309260ff458d897116222c64603888d058e27ca1fec62116190ad60c78266856335342428cb2807f1dac01f41e78d8a) (ReplayFast.packedGroup 6 0x26ca0edc7610ca1076659c88571cf1075e1458b0e83ab3ce43838850834b0e7458a40b58436128415f8b1909b62b0c4fa89d90169068e2dd83228343226449141818d1a06042114187963211dc3cc84c882e705cc3fa8b0e82e72c440b988ef16262334562873d13ea289c5c38393161e21ec4b285a1019a061c587839313ea25942a984e707be17e20c3c43511ca113a0b9cb11119a2b1439e89f5144e0e4c0fa8173161e21ec3b584ed15de0e440f181d90b3206943214173958a0e4c588832903ea233439e89f5144e05cc4b0813103aa06840d1821d0d12061a0d0c8cd158a1cf44fa8a2703aa0e4c0f88689043a068404681db0e72075c2fe8b168e730b641318bf5161d076e4668ac50e7a27d451381d5072607c4344821d145e08bc0ed8b2711122c3c1c88891161907d64fa8abb03ea1ce45874329961e21ec3b5870283e3076c4cd881903e2075c194439387262c3a4ffc169071d0e4e1c989f50ba62a9c3fa8b0d05e208fc4d98b0a83cb07945884393962e25bc4b8873d158a2c3c3fa887b0e861c0c335851f087221745888a6b072627fc38f816500d90e4e4b8896f161e1d0c0c4885d16222c5c2288623049a2324502839316822c2c48a8b0c80db18c40364bb7961e1dac44d8b8f8fda2fca4f4cb1b0bbe27a242ac80d10aa1be248fc801123d183e462860f063518764fa861c97072c5c2288b7a96ff30145874b718b760dbc2c441ad963625bc0d6461d958a18725b7c23b16352d0623a8543102a128431e8305166b010407c4b23819a2c5c21783c6889f2c5c17c844e93672c4c22e82c7136526864d08b16812711d4049486590ca086a57cc0c510c12566265895890af2ce442b894f1ced2bd64928ad587d63b424acc57d0c491e7e37e83630e0a3a7458a82cd0e262ce411689590d6a12b43cf4ac195ba25a44fa8af8922f05bc21148c196121d0c31f48699636121c2f189a2807b00f410b4835963622344b24265964609923e7c2ad122d1f264348b088c3723b44d744dd963227bc5bc8252848f186c335866d16160934027824709ba2c22385c7c916191a1e35f868713a21c2c3a7c63711021b82144c59705122c6a323c2190c8e1d3a3c8c0c71a72090a0e8cb0b16121f3c0e84533962220d429946cb819a1b2a351c8ef0f210a16351828486db099c1b6472d827e1cb2236c46d11811d665ee875891a711b4469418b83162c2206bc0d7161d1b7636e8b1090d7050c4354a17942e2c5a058c2f90161147e4bb851e85630ac45894a8597a62c3a129c2531631110e2218b168eeb2fe4587414989220522326c7750c9924264848b12883b107458d46818d022c522c0c5811635163e2c78b1a94e3154c542461d963618a45f6861c85fb0bf458640bf810e02fa329c24d0ca51d6e538875a89d313a4587418983122c3a155cac1055513be4b584ee87cb007400c86f8874b008c00f86f8853f2c5414f83e50749035605e80d509a1157e01c80ea86af0d5c2af4a8f94c226063b18a4a91a327d44ce409581aa00a404a402f867a00bc199469593ea2a3a317caf51621182659a8b148803182458d42d393020b4a1e8c553149d064e16d8b1306762d0419e4179832605e20accb09161e220431b8a6102b220241e888a70c5e100434a473594fa2342109c1530e6a084a4e3cf451ef62b524d0c30113411d0658c89f5138d10ee5848a610c6e10ea11ac23504321f8c4cb874090d72c241398a6110d52d9e56680ee96b32c541528724966b0a641cf4b2385f22c4a41ec749107924464888b59024e12da579c03910c12bb65918b0e95632c24435c73110d51d1622a804f03551cb63a2872c8c5f23dc11a862e94df2c542cd8375073d29765798b0e94a7033421043e987d20e8a50bc42f147d0bae5898551009e0bac4d94709823a1c2250ac76d110e085a506c9f5154d281e5f78b0884cb2c4c22682648f831dac3e049dd9d821bf41b187050e2608b435a84631e923ce4474895f13a70fac76a49c78a5e166c314483194de20c2433c24d161e219c479499d94b214da48bcd4b16162c2469c861516691ebe3d784d0920f1dac58443b387663b1a161c305048a0b0a472c5e3162d0d2e1a5821a8f530b1c3d443319632086c150833091ab00dc08b80ec91a7230457b4791847629841db470f8a161a9432bc8850df118f610d84b711c913de769892489db1fd446a43bb877624e2201c8ed042e012407c43dd84360b6c15e89be87b70234052432b822a2dba175cb8306690b2603a806507b50a5e6c48b0d1b4a112a13ec01f0032025c19683da817f0fa404b8115017d06fe4e9827c837b2c4c163844d136602743de40079632001c4b78971046a2c5c0de8b1913ea001c2e98b08837b2c4c16380b11329067622680dd858e01a205ac70f163102c617882e3037e2c42003cb1708a22fac58b85150bc22e2c2ee896f12e208d44b489771002031452a8433162213dc003801d00420afc48b838f093e05a450285b1140627d411d869b1632087c14b8217013a0f7449c80fb1186100c0ce819f0211001e28a8b1712ee25bc4b882351002031452a8433162213dc4698b13000e02c44a28947120e1a6c0c48a03102e2b5c56d89d7161102c658b816902de25dc40080c514aa13f421984390886145428d85e1171617740888b19016205bc58b897712de))) (q (q (ReplayFast.packedGroup 6 0x281e5b28b1304b205a43de494192822c6a2f8c5f1162d0e7623a839c8c8f2e3c58741a183422c3a236c9970c8d0a1623682848b7b16f458749f38eee2f42138c46104e1267617c899c8f971f2c585498993122c6a1a1c343162106b60a081ac8e5b050c39646958d2a2c6a288c2f10a2116862d08b0e92b32b5458746898d321a22009c383002510c64b8843090d7124c4ac464d827e21aa225c8f10c9909566e082ad0d72031c6648847140e27cc58682550fda2d3c56c844b0f9208fc69d48df8bc62eca2dec6c311bd0c361868cc88897353466488471529030e6e08791161a36542de80c304aa281c225491f8fb6247a5e9cb09161e2b543c88cc90202281c4f98bd30f2233240808a071b1e29b25e9c2b31b822d3a497c6c9125e0952225c44b169d157653e855c97972e0c58a4a5d8f22002c52e8d8d0d923704154454791fa151a598c1010d712b666c78d8b12152aa64fa85d28a8f19242a34a5d9b022c3c6e082a913e62c345038101055a3324659889b14b9266e4cd8b1694db2c346ca85fb0fbd175615085d494571a4c65949f38016363c364444b9b1e368c225496f961e25a644d8a5c8ebb1e446c0800b1b1a1b222decd95161a002c36686c90bf636046c643b7962a0dd456f404595522ab458b896912e225bc4bb8b09008a2c4c1db85730ad615944728b0f0b52174c3a18b111632110458689f3161e2c4c47285d3163216a458884410e86159c2b285730af2088c2de8b0b14da098c440887b086603143ae89c906621fe401b807f145529b64728b13161e174c58c85a9162211042b2856b0ae61c0c3118189049a114416484dd0662010408b810a93e7172c02980d70d362c2c2508bcb1382154c21980c508a22054198830511aa010413189f2945721fc07645bd922a1e4c0ed43b7808a2c4c58b83b705e223bc5888ad8876f0edc5848aa9162e25c44b780c50d2e09bc58887a1180e1d442cb81a2876f01145898b0915522ab458b897112de25dc446827300a616f40628451145619641378697087210dc588863114c21e842438961076e1444141850916322c2c13d82710f36048c26345bd84e61a6c58644cd8a6216f2022cb09155225a44b8896f12ee29b45888b17089a0a1c3d0827314c20bc459888ef0fc618342b9856b180e154c2668b17044615ac2b9828704e610fc02244cd9616128c3f98a13099a1f62022c5f9058e011447c4a6d962e25dc21680c48e5f1cbc58845118aa6144452545a190f61682339c673161127ee19c8a6d01dd023658c808d0fb91c064fd870097a322645764bc18fc61f025d4c7c1162116f65e085bc8aef10842bb83a081b30a6c06c482d85e223bc50b8b12885b2ea458b4287962e0e04472882c84e309c42dc85df050d107e58b85db085a107a2a2c0ab0951083e107854512712f2621c841e975b0bc44778b831621173e58b84510b9d2dce5b98b16974f06fc5c64ba385e213f40474b978f262c2214fcb1506d60a7a56ac76b1509256e58b844d0f6d23b601c863e810f23b4182808712b5148e2dd852283470e040d148439d3e2c543578ad48d131a2442189b50cd128ce58786bf093113d67a08f43146613d43218b0886cf2e9c1b38b388f0b2c443f187848593025c1648938959728042b346a796722b2c54586a696b31a94577c3e50fd62c0256fcb15087a2d6224bcb15092e2cba019c033042d2b162a8825894a315e42bf82f1105523e62b38a4905e20962403cb1b0b2e2efa218c8070861004e00a801311f128be244884892832b741e486248f971f2c5e4894091832c2409e813914d618c4460411d99be047466e49358aa6014449a8258944f033414a410d88a204324e0c451018a1e6a426c84d1619163676389c11d910dbe1b7858c93b3154c2a18b3c938b398c58986e30dda2b9c37f499d85e20b8c4ce8b1083ab23a40ea4497887a125a12ccb13089a09624bac9751621266e21982e314a1262656b8ade8f071e343c18a4892cb2c2c6a586150c1d24be14b8b4e91c3138c272830508a203e446488e08f9f1ff44e245578f9e1a7222dc55708b5248e017821a905f22fc26d46e7905e2c622dac5b5162d1b8e37186e7151639ba2e2c2ad0b89222658b83750be1039607280f890cb176c2ef8b2490af0c1412282bf093d215658b83010831183e6aa8b3e8a972c5c43f84330a9517c63de8a1681cf2c5410d832d057e0e9c073849e83272c4c0108023032503b607685f10c1d21461228938904b154c2a18b0b0ebe1a4240ccba3162d1f9621b8bac8cef1a44413867683832c4431b81c08cdb2c3c44d866c81bf154406f47df9b4636e23ecc02f117d02e653080b88ec3144c3dc4739962639842f68b6a8dc335746af87d90fbe2c9a321c7eb10a90ac622682b0832711340c946298d161b8230ec05105e20b1c2268551125e0cca304c8010c5116362dd858c86db0dac1c08385115a2c5214cc29906d90c8e1918b0889e32c3444d86a1032913b6021833489d71f94584433796260b6c2a8833710c9085610882150a5e2e5a24bcb150116166c30444818fc62342227cb131cc6034c37644358c3a2c6a0c9cb1305c6064a1f4c76b13110d0e4e88342873b149c41243298f4610d2191c6370c7d0a2e4af892505aa1202122c24509d613c446141f5961e1dac24b41f1962a021c1f441e385e2) (ReplayFast.packedGroup 6 0x4945a7849f0e020b1c1e982a51cc23acc72586ed1462119c5c98ba0808f022443e8b17013623bc22880d1049a014431b876b14c21bac3298555161a224444e8083008e29843b5863705562744238835e808f2c541b5864d0a1e011c28d849501ad0226044889b161902265888b1708a20bac028824d01a21ecc13b8b171636178c7a885df0bb63df422880cf1c9a2c4458c8edd1a9a21f42dd847716120cbc3b5842b0b2a109c381808f01f206ac43f812501121322197ce9d163212842058f31001633245f987c90d92370415484511e4221f45848d390ed607d45ce8703079603e40d58a6d0df22d3c59086ff0fa2119c72a8629059a049424f82c707a639847598e6b1d7e2ce43cf822701a5049625b8125024509de5888b0d010701443d98083162e034458482770b41020e5848b15162e10ac1b5824d08a2033c43e876b0e0603e45d681ab17062954177887f0ba2020c45285a081072c642208a470aa6020c4c68a1c84ef1dac5648b1910fa1b0c36088a51576110440d882704ee0cbc0a980d7111a014c41a83df156a178c2618993126219c2196cb090e7a0b9a123c2f90225026e5898051049a11440678265140e18742a88b09048e22943e0404782d61ecc1268051008e1ec404d832d04362c3400282bf0f2e20e433c465388a20314329474f8f022c4a068cb1701a22c541b5845114591bae22880c50355162e3de882a81b716ec23b858a81a31a2c06889d101b62f0c375874f16111e064d985cd81be1ef206dcb09162e03444e8824d00a218dc3b58a6106be1a5c4478b0d1122227423880db163511c656488a515760a6456b847104c9034658b824d00a22c443c08b0d11360db44a98451019e17340688b090b42268c3938b1a8f032c4458c8b1716121a5c2d08b1b070216ec23b82488d2f033436186c116e61a5c5be462995aa1e021afc63713a218a40628ab281b7036c5c642d1962e178c168435d96220d7455888a683b329cc52b8a4a823b39345888cc91a722c2459c81d91cee39e408e84bf06be253c32142eb96260b1c17540e59b82288a06dc0db01c90e9e58a82a50b2a0e9a5fdcb13058e117417543cb819a0f2c5fd4acf913a22445674c038b761c9c26d4bfd90860a2a4efc9df0c4d14162498505094e159a5f6cb19096e09d255dc549008a2aea5f2c91d16192ea65ce8ac7913e332242ccb9310b22b1a0eacf310f7e0b3475f83eb03a92e8675f81d58de63b541b1895f03a92c962db85ad16492e262288b16970304545f24b7b8bee3acc75d4a2593de2892459c08b11652cfe2a18092966b187c2e48b40952b11dc25049fb867203cc4fd803912c113e6589854109f11df63be8a48937329b46c082969233395454a462990fa18a2414c05117d91c963928b148faf1d7c41443a188720e822e1ce570b85135e2698ba109ad02ae0558bfc866f00840118b1305c6115419b40dd8b7603721b4c9b90fae2c441a48b1281a7034c1b4891895732f1c19a86ee92cb08244b28d3a863710cc18d4319854a0bbc18c4aaf96f62c5a50dc615173a2c7a46cc5c311b22b1c753887092bb352c5c048719e62277416647b98c862c7a3c0cb93158e0cd65458e6a847b08f45c483348c371ee458c46199d3a261c74f45d596220d042ea405980b22aba224c4490679050609f81411016035a2d7c59f0b5d0ab608b8b3484eb2c6423a84c682270bc41718ba880632c3c018838116361544163838508ba2c34400836d163226442e483c310e2286c2498a01102a135c27180c5060a24e4584876b0d3500c62a882c706d62c541c1837f009e05a450387bd04ce186408981a712ba00c458881c711de1e02089c38302d21ef40278a07161a0db458c82c70aa2117419f816307022c6c1b58b1506fe186c0898b11038e23bc3c08b090eb212643ed85a88227117402782c70706281c1bf81690c3215443de833f04ea025c08a811284eb279c13a805d078612dc58482c71322127c0b1849308ea0b6c156461b9002186402782db161206ac3b586930312098c30d4781962200e43c042ad8b522c42104c2ad167e2ae44d385c4840b081410480ea859b3a7458a8f31059930063f6823e97ff1dac584431b806e0c6a5fcc6a50df22c7a5fac93f11f22f52392c42f0e492fce69c810096f711341718b7a8ce734e430041c58436071433942b196260b8c1584bef98022c5a20acb1506d610523daca6b0f69092e080824b19910bfe58982ff1365199658a8ad30cc92fb602784a480db01b458843898b760b1c1c448958b7622525f5cb1b0b7611aa27cc2c708ba13e22f9c5f316112f7e5a789c489f32c4c17f84f9042d2f762e28b1e84eb013c13a4bd59b2a2c7a5e8cb0d1132108a574c42915d113262648b7909892ee62538a5b09912ece6cf872a971f1ddc14a410182022cfc55c89a717392e065988d551572259469d8b9c95ef2c2469c8615177125a65988561199225a4659492f8d7624ba563ce87158d2b667438b808ddf3a1c37747bf9d0a2e02371c7bf0dc52b563df8e708dff1bfc3714a958dfe39c2148cdb7052123e66db8af68f231e446c647c98f22363a005c7910015031e0638d8c8d73031c6c7469d818e002a2f7c7c90bdd18063e4869c8bd31f246c542ad855a17a22b0c2ad0d71040608085e88533158447c4015802a0a6210ac6010429)) (q (ReplayFast.packedGroup 6 0x2c5c1c08b09040a2c445308b1311de1dac43d8b0d0fda114432387030aaa09341648815055a086a117cb09161a2edc5848b15040a2c440848b1311de0ff46598b0d0fda3b747308dc11b2a17ec4b4869d0d9a392c15485ed0dda3a74233876b1efa3d447598cc9108e2fcc35c8a6d169e28c45c98ebf0df6191c32981d9045e22742f58ed505d60a2c3e88b06840b081458c8b17021210cc58d838106aa0bbc1ec420596122c340848b130fda041c5898b1714b61cf43b5887b163616ec062843311da174c249808f05d20bbc1028b2f0b090f6658d83810af62cbc40342bb9cc22c4c486842a83270aec0c9438587020e14391435594762c5a11fcb17018a023a0f1c76b114a0f7a0eaca790bd5042658481d5161a08fc1aa81e3161a0754584823f10f610d422e804f0aa2042404e8b170062031447082990be1078e58c8aa903c628321aac76b10f61fd444d891f144e2c5c0898351889a0e5214cc47b13fd08fe584887b03aa2c343fa8b15159208fc58b83510b4108fe58a83550ed62a14659856119922fcc35c8a6d009e2c3443d843508ba042404b80a3108e102c74e82c70aa21dac6ca87f51ea237042d0823f01862d3c0668d4d13fa0ab425b82eb04e21f447bd86e308ce2c5c28780311e4234e476e842d1622392c530809b1caa0a6416684930c5e127c40a838f17761724182816f0fd614621aacb191552296c0b98bfa86a31dac349804f0a1e2c64018844d058e154445280cd02262aec50285bf067e20e44c88163151909c623b85f8826b0b1c59480c5009e11342a880df04e21c9c60187bd0f5e04d445f833f055a0d441aa826910ca26620eac7f503aa2c243b583d91406280406b43df940608ec029862c80b7010402d80f887b32c4c58485a916222aa458c8b0d03aa1dac2b383d9162a2c5c1b58ade87b32c5c3fa85b707b21cc40a98ac915762b6c56b869308a20c1c502876b0b7a1684329888d106a033434b87a307be2ad416485df0bb608a40918bb88b6f1fd45648abb0ed6206c4794367952a086a0eac1d516121dac542430787020e1431042f792e20bda0eacb09060e2c5458685fb1b2a32cc2b0869d0d9a33245f986b914da075472586d516262c442f68e9f11de211c3b58aa914c216a458c8555092620541758b0d0bf636546cf872b16262aa458c840b1e4221ec21a8f511b8216843e880cd055a2c5c76e86290c3a16ec7bd4307860e2c642058f21162e0314228879b1cc22c342fd8d951966158434e86cd19922fcc35c8a6d03aa392c36a8b13162217b437688ef108e3d447598dc1169e28c45e38b0910f61dac21a8a610b520ab42aa8493102a3b7417580b50fa216ec72a8f7b0b6d0c1e5898aa9161108e672b8e6b06cd07560ea823916262aa45844239834a2c620eacac9196615846648bf30d7229b46e08b4f162e0314228879b08662f4c4238e61161a1fd47a88eb303aa2c4c5548b0883ab2c64790840b161221ec3b58435047e0fdc32982ad1a9a227417587d10dc6243476e8239092607547308cb30ac233245f986b914da2d3c42382eb0fa224345e986e31632102c7908b131b2a3d4475988150aa60dec7268e55157239ac08e8ad91d7e1bec38e836312be19f20eaca890436034c15f84a1178e16ec3f386f11ef625dc1b181d51176108459c88e91cd6257c72a8ed51c9a3afc1838b9311c63a7233ec8e911763dec302c59709b908e676e876b1632102c7908847199232cc7988e61162636545868f511d662aec2d48a050ace2b5c3028e4d14be1dbc2c68e55178e39ac3788b3906c62b640ea87051d7e3dec11c8a9515ca1be469c8bba8cf32c642cb89ee8ce32ef4401465390ea2f5a314c36b08a2287a30ece611d661b9451884671caa16de5b581d48a332ec433e450f94b627d414c44979b5a21346d54157804600840694145828a051c1b4415582aa055c1b444718032006c0694435849a0fda215cb93177a026a213cb1b0fea10d21e9c4d1078221421e5c9d50df10b7658a81dd05ba125a135c72f0d5907e60fc81f304d507c658983890e9d039e0f880e68727034c572416182c20574439435f9182144c1aec68506ba26c415b435d8d0a25ac449432f828e055c39b432d958a2c4a18dc6a71d4d0bae69c85e885572c4417183470635011e02387ed161909de36186c10a2506ce59c8ad8835729642898a48831710fc1a541078ba627ac0fa89f7114d03462db845903cd020e5848a5b0e7a174c4f589f7010502ee4868858813739543144089964224fa041cb090e8602ea023c04710fa2e143b58b08808f011c19680d1008e020c34a8b1b16222c5c228887d05d62c244fa876b0ba60e4c38185191795020e041876b1611020e023887d01a22c5c33586c30d82144c028824d08a2178c0678b090ba61d3a023c04710fa2e143b58b08808f2c5c028824d08a2033c0448b1901a23b7404180471611020e58d8f7d0bc6176c2ef874f0b7611dc7a885ed0106093404d876b1611026e58c8451019e1d3c2ef85db0bc621f4381866b01f206ac09286c10d8627443458b1908ee2c24173864d013616a40a981b3114e13240d48b7481371b04530876b0c6e2744326818b06ba1f8c13287c081072c5474f859501061dac584408387d6370458c840b1e6233245f987c908a23c8443e870301f206ac0838a6d0186) (ReplayFast.packedGroup 6 0xab454a89c1043509560b88b11162e10cc5c641f984be1e620f9c0c5055a2cca0b8cb09161a2c5c0b8876b0c8e09343f6887b0bbe176c0418b19018a07cc22a8745024a27f20f9cb0d162e1dac323824d14c2020c58c8477018a2c4c477855508a21e6c2dd8815055a0d9a0b8cb0902e20e0458b417194c21dac43d8083163211dc5868b17018a01cc1b8855502e1062e2a8818a83c30c9c3c4417188a21e6c4d185bb102a10d415680b481cf0c54430407381062c640398b11076e2c5a039c07316122edc5864073962e2c541ba80e708aa03145a385df135a392c20f8359085e3b740418b19081611dc7988dc1161a17ec6648b310d3a365436682a90fda3d4458a882d108e3a7c79080cf161234e443d876b0f82300408089fd1a9a1ae40b8811902362e74536856b0b5a2c941a98b4f1efa1bfc233807316421f4404d8e5513ba2b5446c8ea717762ce46598e6b087619340fc8e6281cf020c58c8b1311de2c5c58a8375085e033c58481e10bc61f040738cb3087619340fc8b0c81cf2c345898b0903c2020c2f68e611d3e2edc12a86ed08ce2c5c6e08d390486082435c8b09176e332442385e912162d3c58985e3070e35347a88b19081611dc7988b150b2a0dd42178e9f1dba3c846ca87d1057607cc39c8ea71d8221c44e986fd1efa257c157856b11d21c1479c8f4908c60ffc1168a6305ae207479289251086039c1db8b1881cf1cbc0738bba83f318dc530876b10f623bc3f684e901ae1b4436086db0dae06a44908bdb0b0e0c9c1d38699137619a2073c3e5074a039a0f9ce55076e392a0f0cb15162e10bc5c641cf90f61dac0c441b7972228fa0b8c2450aa20b0c0b187f68227119c3794083961a033c1c28427036e2b4c0418b0914b61dac2f9887b0e7a05c445e8bb7022613a43238c0102b61b6444e89ad16220d740e784ab0f6a2d1436585d303c229c413c86ce839f2b4c5848a5b10f61cf43b5817106bd06de58a8b0d02272c5c0678385084e07cc2ef85db06ea020c5848a5b0ed617cc45e887b0fda03145db8647180213a4126815b08aa013c4fe811b0232091450b85db0aa20bd417d81130926144c110821702d206dc3fb81cf164907ce58b80cf084e020c0628b4681070e145848b130106124c2e9406d887210cc036408396260e14584876b10f6033c58685d313d627dc1e581f903e613bc04141f3961221ec1c2876b161a2c4c4f585d313ee0f2c0fc8ad30fda2aa445e803914b61cf40b880cf162e19ac4228bcf056e232c4d88a290cca17f42f281f317d50f2e4cb897e83f32c5c0678385084e2c541ba842f1d3e2c2458985d313ee27ac43d8b0d0fda03142fd8d951e622aa47be876b117a00e469c82431ea2332442381010d7229b44558dc1122a030c6598b4f1dba35342f487d10dc60aec23383cb162e0e145848b0d0fda2c4c4f5876b0ba627dc45588bd162a10bc0628aa903f22faa1e5cb111c96395439c8ea71d82274c37e83cb097e0e9427a88b310c2277418282a31e3d0f2e5898aa91efa3d446e086a51dba1cbc5fe41e79622392c0f34385962e033c1c285e3084d0e1658b8385161a033c3f68ac110d10e160e38b1486af2a0431342f78072181a0ebc2e316ed069e5868d950bf62eca086c0970219067e1c28b1482e709ec26241278ab6049c3ea40cf819e2c5a083ce4b16222c4c73085ed1735033e08380cf162a10bc1b58818819f2c240d3895903ae041c5788b1716122c440d380cf14d605ca067cb1905ee1144062879b1622075c5848107034e2b2443d8543161a1fd421a82ad11c22cd45a08b3f053225dc4b8851f04de16c42e08a0506022f2411d84370812142450180cf0c62230c3c2819f06ad0bde0838451018a1e6c58481a710f62c342dd84351681075e5848b0d034e041c47283cb05ee126454281d70d8e1d94500883487970f2c08381a711ca150c3fa82f310ba12344b685c9162e0bb42f085dd08a203140f6826702d20f4c1c743cb96122c441e58a6b02e6069a1e5cb09034e256458b8b091622298422880c50f36041c58c8b11034e23945848ac910f62c343fa8507086a238459a8b4112e2147c502830304760a0c13d82748713086c15f882e866b08bc352424999661d5a117c847199219ca0f8c7b90d49079e72a8738838f2c5c06285ce834f2c6c0d38107045e121c2dd8248834f041c58d85e3162d04d623081e68213193c3e24107961a2c24083810916362c5c1c080c5085a069c58c8bb716222c5c1c085bb058e154406f8135071207c42f882fb162a0d54088c1c7037e04420d3cb1b162e2edc2dd8381033a154413884b7132204d447082fb034e2102175c80d0fd60f2a164c9f709550a2e3df833515b109f62ef845a824b154422e812504e107162ac858d0389036e58d85db0b22036a117c381162d08163bb8a7d167907de3bb841283db10cc1aa41c58b061aca0c6cb190b2e19e4198410796121dac43d8109163616ec58687ed1626081458888ef14c22c5c117828b161a2c245db8b13161a1fb4584822f162e0814588810702122c6c2dd838108a209f45b8873d0ed621ec062842f145a022c20f85df0c8e174c1268493055a11ac0fb8629038a07cc0f6816301de09140c6428b963211dc3238bb70e0615541268815055a18a2117cb0d16122edc0848b1b045e2c6423b85bb152a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf674e8b1512522eac28cce610a322c4a39cc9290e6f170c18d8eba868b2c4c29d834506791cd64088b3915f91c76386845b0e391cc60d98bbd0d4d1c5e3548bbd0db10a160d98b030e2e1a14142472787d61baa38ec6fb0c0608b2215c51308551c5e1f5811288df02242d0442b923a11ba142c36312be0a121ffcb6d0e1a095411681ed0e2610ac22d428594ca0d7c0f9871307fd0a0614284cd1cae0a02043c01f001e021a145cf4b0515116e7a5845a86433d2c19047159e920a2a0f9cf4903e51c4e7a4845a8e0f3c9c79a47019e4a1c5a37ece5715a91bee7a88b1c84ab3d4412a42a79ea20a9a301cf510c050cbe5e3832e8ddf1bbc197446788ce0cba378cbc70de11bce37786f08dd71bbc37940838106242a372cb2112151a9e3538ad88db31a9c75446a996723aa2335c2630cd505ce2978a1902e510de354858283c710dc0f145fd8bfa2c3a326c64d161d10962438424802b004400a423d847a2c4a068c54f01a10e1615983848da32d3c49783848cdb27e43a487ce84ef2c3c2fe82770ba511be237821886cb220435f8547123a19b2092c745024a279a0e5c53d06ca072a2aec0bb0136398c2ae8e4c8d9f25c43fd46cd803e006c0b18b3e8d972c2c0b180a9071d016e02d8b0a8c67298431946c9805e284c1c446bb9d660fac0ba46b594663322215c40b085511be3a4846e8d571aec453462596361ad431241458eaa2d340a288850d551aee584873305cd1ade78f8a648d6b2fc430f43b1962e11341d8469d860e067234bc0831b3d1a564fc877c8d27102c78f468b892627d45f546898d5e2bd2342c3eb152519f60048d3a8c4f221431346719a722c247258b110d522b941d2880d175d19a66c08d391b2a18045868b0916b221ba332c6bf0cd9194e58786bf0bf9181e3b58a5f0acd17065578e60826b150c2f085c1026917ce4958606823b15846c080c71a72082414b8d89161217cc39582eb12360472295cb110c6e1dfa0e5c4df0a56072a326c89b15d901365898551009a0bec12c462d9632149c5f643dd87ba2c4a15ccd811a7208246c48b09023a0ae4316462f944602ea316ca23110a36045fa8a230c4f1c2c175461d962223d41a1461b9d7611c458145fd91021dac27445f39b0224fc2d045ef962e11540eb45e99b5a288a1a3c043068e02ba0accb0f02b22c2210ac26304291796400889911e5173e2a9898f0fe516fe5c9885902ae11c451a8a228b7b093441445959a96165458541598ec605044408a61017212540ac81f511e61b0c3d28b508b630fac2d88b148b6f36041fd83f517f216c624b893b11b916b647782048b432f541484595961234e430a8bdc8b2320dc49041e783ce3a9a2c3cb0b14fa1d8c3e54199962223bc0cc41e59622233453581e4897f3d2425f45839cc22c4c33882928a3324a427b83fb120a1ab2287c7630f9514262b0896489eb1ef4226842089df39541b181751cd613264af8b3914ca3a9c7a48ebb144212fe1af89c686b70d6c16f431986322c4225ccb1114c225ec4be8282895711443cd42399992211c08e41e78472079a246c279045911ee5a7890c88c7011c58743bd90c224cc1de446196b608ac2f5445f9a72082222dcf5108c510ee7a4832088573c7c3f84427962223bc3f04425892611dc30d4415886621fc21240cf819e3932209c24d0c451026249847710f10ffe0f6822c87a7129c2aa43cb9d76051458143a79a7204021aecf2506b90e167308b130dda2ef437f43719da2117a1b3c7151e8d0d7e474870686bb23a479d43599d823b5a197cebf0df50b5e75f8ed6859b1a7436642c38d3a1b22005c00b0d910ade35d86c8854f3dec389428b9ef61ada13ccf7b0d6909567be871283e73df435b41ed9efa1ad20f1cb5515d1021e0088086802f2c6427284c901321fda00ac0170029075e0eb8b1683c307b458b40d18bbe03420edc7630e69073e4598b1482830504587413f827e050c0ed419383262c4a0d6c7d71615069e2648b1882e33004587416193e62c3a08ec0830bdd043609e81ac817702ec15d4083841217a2023c083008e2c6c3fa81cf1611033e2328d4c817302e45844083961a033c02387ef162a2c5c1b580cf008e1fbc0868b1101062b7c58c410d819e011c3f78b15162e0dac0238b17019e1fbc58a842f1032011c58d80cf0fde2c5c58a836b105a0314217808316322c2443d876b14c21f0421a855509260ab440a85a70829011e5868047176e2c22061cb1111de078410e407380fe12e2023c07302e22c444d68b13161a2c2408e80471efa1a2c6648b311a72040435c8a6d0ed621ec3f68e610186393458b80c5019e3b740418f21163211dc205859709ba05842f1866b0c46267c7a88dc10da209346a68b4f0d122e7437f8a31021a21ec73b8e79119e0da44ab8acf065d04365e3810d0106137458c8b17054a07ca086ce9d17260b3459c8e6b1caa1f44590880d0fd608740028305021a1be20b0cb1708662e32023c0cf09de21ec3f682a7127a078c0238160823b05c47268b11135a39846648b311a72040435c8a6d108e32cc2f481a71462030c37f8b090ed621ec58687ed1b2a2c4c58b80c51dba020c7908b1908ee102c12a85e30c463d446e08915049a1f446a68e55157239ac08e828b0b2e137413c808309ba2c6458b82a503e509e61668f7d0ad6) (q (ReplayFast.packedGroup 6 0x144327816f09aa0e3c22888190a7e0cac1e0821b021e2d7c4f7410988ea22dc31e816f021212aa086c0cf161e22645ec8b09122a1d4c441887708d2043409f82cf0d8a1a8a09fcb0f122a22643a980cd162e04fc18888ef02610dbe2198475058e175c226886d096d0d1e58c85a7054a1374599413f961e2204131875f1132172413d88c7068e04fc11284ab035a030a09fcb1908ea12dc5f6850311de20cc26d878b057e04fa1a3c9af0c590c4658c84751102098c2938433135e18b4150831104362f8443189ee821b033458b805517b21b4c53588cd021a11443db87dd02ee21142c84329818a10bc077431f908e332415c88d3008e352a0d7c1171d8e071415681af11ce0ecc1dd42e581360b9415d8e4b08ba0d1a170c2bf0942138c3c2413f88ea024c31e8822819f2c3c5ec88990eee188c14a80cf152e2c3c18f88fb0eee159c20a8b111c9a297476e8161196615841b78d81018e2f6444c8295019a188c53e8dc100aa2b747598adb15ae2c2457b8aa910ee0ca43c9829716323c8409f8b4f034a1a6c37f858d1992211c5d682b908f9033e0678aa102fe159c2e58b970ca1033e20a8b111c9a297458b84331dba0584659856106de36040638b0f17b222643bb862304c60a546e0805515ba172431084930fb627d46648b191e42211c17081a5074e0a5c5a786ff161234e415c888310ee033c74e84c109ba18a2067cadb15ae1dbc30a8d810ac2031c1d38297169e015456e8eb30b92026c23383630f12257c0ba8359038a2a2421f80ce88fb3a743d24415870e2c221b7c17116110b9615d809b05ca392a19fc5c5173a0c66659877519910a0627f85010c2d09b61408d94838b071413685ea850f352c0ba83590b1a2c0c37088110c1e1c04511406b8e6a12fa02acb1700aa0a1c589806b08660154178823e80d723bc5884055850e2c4c551833f00aa0c7c587405580d62c5c5858b0f06de0cfc588843315322a8c183828716261054587833f050e2c4c02a847716322aa4584405580d61efc58b8b0b161e226c6e08d811a9a1e441b7833f162210cc54c8add15460c1c7268a5d050e39845898aa51d663cc456d8ad717b217245848a3313261dac2e9860707223b74659855314e6159c58c8f2104c61e0c43b845f094e102c55a8adf152a20546af876f0bd60a5c69c86ed169e171451880890de220441b181b30e0a05d44af8a650e26180c11686fb1e8a1fc44948ebb16063a74045831900a9105625588b508a21054584876b0ba60b1408b8037055a219c43044158ae6124420a436f962e031219fcb1700d62c4446f42d197d22c3a162cb1908820632035c06b018a2c5a035c2d1161101563fc80ef0436015403582c5165d0b461688b0f050e2c4c55185d311ca0cfc58a88cd0f760dbc5878b150eb60a1c5898adb15ae2f644a2894708d2275c448876b0c450dbe0988ba6867f2c3c55182d1050e2c4c2e9848711ca0dbc0ef81dd13410b46587828716262a8c16885a916110b4658b8b190b9211f43a882d084d73acc49484f70b6e09aa02ec05d067d029e05385448d3b027c3fb4287961e2c2456e828715322a8c58b8307089a1a7416385c90ed6091c062882b085a15cc5888a610b520f44364446388c605c458547d7962a10bc0e7469d95322a8c56e85c90d3a2c5a3e8c19d162d011e0238b0e8c8b0d64475426d84da29dc32247cf93961a9a3e2c0bb15162e4a353c1b315ce1a9a30dcd4b0c362c2a0a3c14712bd1efe587804716162c340b88b088f73257c3dac6bb028d1cf6341873c8dcf044c549836312be1c1453282550e2607b4116414790223acc0a3451996362c6452c88d113ea233447b88f50a321b9a3d9cb1f05150cfe016833e897312e444647b1872a2c523cfc9cb0e8f0c6c5738b028e4325dc39046918d062e4c3cf46419616000c32084b709462d4a0b6c4a5146e05b2322c1c50e8e1a4432284ac8e3f0bc427e83c68dcf1c7c373821887bb235446283dc8f4b1a0c04d879f86c605d43cf41478796051c16b47a386c61e7e4af87888f2f05bc2e747899e62102c1af475997261d621cdc26307350c3e3508add061d186e5848d3914350b5e7598e9d162a05d416b861b11611e1626a826c8d672c2c1fd88dd095a1acc00d864504da20943c0c16f01250f2e74e809b10223a7458a817505ae0f2c256477f973a02223acc72716061a1437546558a12352c585828f0ca91a5e07e89228cab1a5c42586548baf15042eb45bd865616f4464440f9616225c20746f39d660fac57d46cf92be0d665498b7b06b10d761ae86ce806700cc3ac46939cc2243437941f18b6e2c140aac15702aa11c40f84321960611c4352427f8e1a09fa145c6a5063509fe383828b04fe09e419083679e8a1a4c1b3476594462bbc044443b937a10ea3a2c74500151d563c8800a8e8b117c3e4474397e61f22044c08917aa23e2238c15708e228d2067ce611626079c581886f019e20420a6ce9d03ce3aec1ac814d07ff257c1ff414d9d3a053239bc95f02ea0b5c2db87368e7b05d437543ff85aa0ffa379ce6116261bcc3788bbd10211cc67308b1313961cc2380cd950f1d1bae1b1895f06bd1b3e380840b097d126e24d8b0a8a331b3c58d431b8b860c6a246c6eb13da1bba1afca6506be12320a6c73d029a14620f3ce6103cd123615387130919) (ReplayFast.packedGroup 6 0x2c6476e803280d7370402c8b0b008e36043c88b0f000e00f414b8b4f00b6211c6598cc9057200dc48c8aa91e422c643e28e9d1dba00ca01bce4d1c9623bc2198b0f000e2f643b580c515522c6402c8b0b0b920f9c3e085530926280c50088150942035c34d84ab060a086c01b8af88067011c6c08dc10f2200f44978297169e211c6598cc905721b8c0628add0956015475985c907d6022c217836b0b1200cc10d8a3502c626447308693121a0d8c3c4895f02ea1cc4352822f1b29016e02c8b0b008e36046e08d4d0f222c3c003803d125e0a5c5a78bd90ed603145548f211632015456e8eb315b62b5c44d83e90932062476e8cb30fb621dc44185670b521dbc52b878d1622393469c8d5f034a1bfc2e285eb0112246437883630f12257c0ba8b9303663a742e0881080af011c6c0881b1b2a36b419a403d88be2fcc35a8cb2800f114406287b7000d00ce15687f904c610d2003c451018a01645878adb15ae2f6458a805b17161dac01980070932062421081e10d8a1b1c37486f70fb621dc441843909fa2c440358a61031e11a44468a730e5a275c2298634800f0164585854315ba016c28d85150d96172402a8b0f162a001c3b580330bba2e2c09a80c5088600f2003cb19000e22b2019cb0b0a86146c28a86cb018a17241c1837f080a0db458c84a1011a0c140628b0b0a862f64326818915f2098c086821b006605a402b408d8956086c1bf838308a203142a18117006624e40b483c109a100f6250830508a20314255893902460e2404e87ad053200f202dcb15018a016c1378059161601545ec872316320234219839d05e60ad43a6408d80b22c2c02d8b15018a09bc587805517b21c8c58c8d3915ba11d42e484a1008e0644790871f0ed600247308e9d026a11444238d4d1b021e443aa8dc11d663cc456d8b111c96109c2f6875b0c2e0aa4376806b199212ac5a08bf3173a1be4134843510ce365414b808910ee32cc2858b4f102211a423086fd06361cbc39886ef05ae04c475d86ad055e231c55b837110262994165827e80d72c4458787ab161e2c443ad876b00aa2b6c56b8bd90932062436286e90dee1f6c43b818f0c4211a453984850cbe275a02dcb15161e015456d8ad717b20bc41768b110eb6016c44d87ab0722126443b86c50dd21bdc234818f14e6275c2cc865f026225e44c185e680b7031402c8b0b09562c3c58a82ed16221d6c178813508a2150c5ec85c90ed6145c28e8a610d9602d402d81170082219c20982690e3603041318877060211a411181690c56015c26c815b10c203cc3f2888d0872023202ccb0f17b222640678b1700b22e2c58481c7162a01ac02e40c3859a0b0c2fd8d81018d01ae0678b1700b20bb45888b8b161e076c08487db0501016658b8059162210cc587806b019a0f1c0e280cf11322f64584838b122a098c2838b170866206408688d506da2fb410d82a1163101ae587889917b201765c78b0e80b32c3c44c8bd9171e2c5c067828716323c8442380cd00b22c8c1e387bb08722c245ec82e1161e1d7c30a8e4b1d3a2c5406680cf08ea102c2f68edd1132370402a8add1d663cc456d85c902c223bc0ed839102122984213817119662a8454b87db10ee36042b081c9199206bc0638813074e24bc14b8d3905722d3c37182e50d0605d41b1895f14ca12fc3f889291d762c0c408826d1cc200246a5405996122c3c06680cf050e2c6423a840b1e4217b44238edd162e22646e0805515ba3acc7988adb17b217243af82e102e20e2c48a8d811966098c43b8561018e016458786c50d8e1a8a02cccc908a20e9c3db8297162a3a745a78059019e2c3c0668b1708a21edc58a8bd905c2245443b84690bc22c640c88adb087210cc2148a7d11de2bac283810914c204c43158aa1152e280c500801904f6231c3c5884504ea198409184e7035a19bc30880c280b3147c09f81af00b2235473086d1020e392c341817506c6257c15c8a6500d50166163854100b20174430428788ae2c3a0e2cb17019e2c3c44c8bd900362c243a980c5038a0c643698287162e033c217836b10310a1e58a813f062205941434319838a2c240b88bd9122a098c58b80c5003e006c0678b1908ea12dc0a8831901160dac1cb87a70b4e13fc105809f01250c660848b14850f01b428f41c59b820e945848d390496090c35c81711b020a5c5a78bd905c22b6c56b8b0f122a21dc3b7892f04c61d7c58b80c5113223cc49d801f00363b74067805515ba3acc79885c91622393437f81c5162e033c5ec80c5162210cc02a828716222c5c0628b82850f2c5428f8722838b2c64790862d08161b340d2836f054a352c0e28e611d3a0cfc3418a31172602241b1828710221322188c88d027d0b865878883122904265878a7d15d62a840844281819e2c5c17c8e61161e2b745788b11038e2c543ad875f0bda392c74e8cc9166203144238edd1132370402a8eb31e622b6c5ec85c902c2115c1c8851702e232cc58c8f2110ee36041d3840b035e031c4dc82c3169e0e140838683057213ba115c5090632257209fc10916110436042811501dd042656d810d139a2b5c4e780cf161e226402a8bd90b9224543a9875f10ee275c20680cd08d229dc534866f0e4629dc1158303162e2c6423a819109ce0b84084874b0cea04fc53b867502de0e3c2288280827f))) (q (q (ReplayFast.packedGroup 6 0x6f4062844d16221efc0948629162a2b0c58c857b042e053c42d88c9031e025c04283d7015a0fbc1054081806e03140038b1315ba113401182c70b920ccc4df802f09b6134431480fd0fb22c5407d821b04ce040c040809107ae030418340698aa62b7400389b31616043c01b80c51626113401182c700aa17241838621107201a40b3860d08f22c4418e852882cf1dec3b9888d0f61043e01b85c915ba001c58982c7037a031422680230a820be413289bf09f600bc2448a2f0c52136c58a80fd0fb203ec10d82670206020404883d7060e03062978ac90a7100de2e48add000e2c4c16381bd006e15043d482f909f6122201bc5c9000e2b7458982c7037a02a476e803681532c4c585855102c626543d784d3012a02a201bc03702c232ca01bccc9166236541d386b9137237046648b310186007c00d8227018a211c01180071cc62c4c02a8add1d663cc45ec8b4f056627140b385c915ba001c58982c7037a13940878847199217240038b13058e031401186550182173c07f860d0f7e0ae401b416796323c7c05a8b4d133a06bc468882d14ce2c5474e8e4b15862e1c456851902ce0ae42ae816a835f10b4588419f97261cf20b5c3cb08ce1baa098c023000e2c4c4ce8bd9016a031416384fb01fe154c306842d1621043e58982c7009a149207fc763161103062e48add000e2c4c16381bd018a008c04f815f1b561ef4511803701821cfc26784fa81831394251860d0eee2c3a01bc0071cc62c4c02a8add162239341a48433006e069439088ac80472b740038b13058e398c02a8eb31e622f642e48493018227d45018a0116323c842058b0f1b822c5c2268edd035e2c2c6a588a302ae267c44c877719920334659884717e60a3c3a18745037a008c11383a509ca1b946ca87f71506128c5a78655013e057c33a84a5056627146d587bd02d6288c1ca8b151d3a12b40cf40238b922f6456e8007092603045018a0113ea2c6458b81af1616267c6598745114633243a1884717e62c3c3bb88990c46055c0668edd162611346e08f2100460b1c731805501fe008c0608a0317b228042e48add000e124c4fa8b19162e06bc58588a3060a2c4c163899f19661d146648743108e2fcc58787771132188c0ab80cd1dba11346e0840b1e42398c02a8eb31e6205bc6ca89b90caa2d3c15989c503860dac74e8131021e010c10d8a89031e071207fc4d10fee36544dc81c906d63a74182874519921d0c5f988471626113420582c71cc63acc7988d95137219545a782b3138a04c41eb810f00862a2407f81c4839319545a7842d064a0acc4e28e4b038600dc40f85e8838b1cf46d5862e82630dac74e8e63012e0ebc06985291d8e392c09841c39dba0b1c1ea8069085a028c0698e4b076a00dc40782b8837b0e0c59441af962611341638233009a05a413383d50379067e05d873c831f019c305414786a22c5a07dcb1308ba0904464821a8183001c58984930b9221240b787a900462f645018a01147a291434d830508ba030406685bd162e086c02182648183001c589845d161e2f640ab82951616174402780c105fd008e0038b130b92051c5858023031e001c58982c701f6008c0a38b0b092617242eb84db0aa62a3c584418f9622063c2a082b1162d063e24989f51632138c1cc84a31612129c4c04157961e226402e40fb89c627d458c4023962e063c0a38b0b15ba0fd40ab80050042008c54b8aa10926001c58982c71cc601547598adb15ae172422681c301f60b6c07e883f07ae392c2eb84db09aa2c5474e80a30aa62c24520840f1dba067c454849b076a1f340d7882083870bc40a38b0b0926001c58982c70b920cf41bc855300a227d45208b1909c613542528899161d06be2cc87c2833f22b47908b191b2a3324598895d0e86030c4dc86d50dda1a445188dc1169d063e178814716162a84249800716260b1c02a85c916220d0458b844d056210cc1bc8553053e01444568a411632138c26a84a511322c3a0a3c4930b9212844fa8b18827f031c14b87df0cae183a09acedd085a0aec39e413194621a42084c023003e070c12740cf96222984477845f17e632cc6648547086208ec5888637068610c43d040379e422c645188eb3006d02d61b5819e813b22942d5408d8e161c42035cb15053a1c9202dc4970e16196a02cc4f70de62f1202bcd810e56189c2d0403d9b022cc4063895d052e352c5858b091a7218545ce846e800f001c5844037902206cc37783630f721e22019c9190f8a119c1b187370f11001e58b80591616011c6c087911b822c3c02a8add1d662b6c56b8bd9000e2aa43b58b191e42031401e8297169e24bc01b80330dfe23cc0fa88911036229476e8d951b5a159c30385a90f1e295c3b78b111446069448c85eb0de20d8c3c4895f02ea1f140d98e9d10220dac2f78e60806700dc02d88471992016458580471b0237043c88b0f000e00f44978297169e2aa47908b1900aa2b747598cb305721b8c03580331d3a119c02b82f109fa0d5476e803106c63984046405780d6016458580471b0237043c88b0f000e00f44978297169e016c4238cb319920ae43718add1d6600cc74e8467162a00dc5548f2116321dac02a8adb15ae2f640ec8edd06c61e244af817506b2163418d89d700ae0e42046c1470f1100ce02c8b0b161e001c02d8aa91e42) (ReplayFast.packedGroup 6 0x61c3cc814f098e0a6c143427f80ba2c5c587827515522c641db827f14020a04586427f962e2c3c02e876b04ea2aa458c847701f6129c2cb8263086609fc55580d70e0608f41988b0d162e2c3c3b5826303121c0c01184ab161509fe58b8b0f00ba2aa458c83b704fe2c3211dc56711da18fc56584931556280c06b80570e0621840ad80fb022e045411d885b0442053c43f823e850f22d42014281961e09fe0038801157509d658989ac814b02945e6426f88660ef2136c021003a0b1419b41c7822a045c1984199958627d455d414981460872070c0e10745017602e88e50b69017602e8b1511ca071a02ec05d07022c5a02ec1991712017445a88e5029221520ccc26d037e011458988e516322b0c0cc88e515e1066658881c715220662136c8e5171909ae530828280bb017458c859711ca2c5c1c081a30ea21064228405d96162c344728b0f100222641358b110f76033402e426b961e2c2c1358457162509ae47285b4849724a42fb826a80e3029403840318496352c5858dc1161e00c40448cc9113e0cfa134cd970b650996587880111320a5212bcaab0bb105e64d78178849f2c2444083228483097c19c423d822e235a119c6af05a504c64088130843f36046e08e4b15ca11c43388d94843b045c46d41f192aa2c6a0bccb1911aa13740bc41db8eda1fe20ebc801000e2f420e7cd8103e1072666483a6838b087c58b81830f7a085c0df82c104f60a0a0e1cb5111ee2a3a009c07f002506f63c88b11052e1f7c22f8b09092e1c2c3198cb283772c243f58d5f1aba13ac588859d05d60c9c21c808505b218aa0dcc1471625038607081ce835f0fb4150835a831f2c5c1d88247161d06164188a6107322c420c1c4f5162d05e6293833082e704345c0843905ed04c66c0813080e30e8c3fc8071111505ae04d8b9308e216920b4c8f7109d059e215813b0fc61de4236415f94fa1c7c526414b85e20b8c1fe4131960605543cf41298cb6052c5858635043a28e428740d985d2120c06c410f8d0e32ca082cb150fa6034c4da81850cce14bc1ed403d9b02352c69c824316162c2430a860f0f1e1e4414b8b4f007a0a446e18cc914561652081ca9b149d03fe34c8b15136a224c340818302f220f410c40fd9632029c0a881a681f7181458c40c18a220d2a05acb13069e13b410d40ad80722be2055ca8115c2277a054cb1b000e1002040c081163502662c18688812b0a5c3684081800e1822034cb0f0037370458b8081161622646a58801074a10bc0548d8101161e440568157133e017c0628cb30abe142414b892f169e006c0408b0b10022c5c06281570fb6051c1238b0880371d5c04486e301022c2c44c808b1002017c00380910156029404c8095162e031449d8d811dba0e9400f801b1b2a2c7c35286fd00d202443bb808b1dba2c5c4bb85ef142e392c05885c316323c84353872702a20d8c105878904ae257c17e89a50d7501a6200861f0c4a21ac5018b191e4201a4512815102e62c4472584a70416170c12b86a70e4e0bf41b1817b0f121f8c4af863b0d0a186418d40ad815a03344ad40ad810220040ab8b0a8153020458581711611008e13180228133027c04c820a812b15f42b787f681032c5c4008007010227d42908a17048e2c22040cb170102285c04a8b190926154440a4095848e2c22048c5a70e8102061b58b1680d32c6458b84551002001c0eb82a50a42124c1294057920e19aa02ac6e30f49001e0038b1680970294272815100fe12a439f869c807f2c2c347879713e100de01f834d037100c60808b0b1a9618543bf4023922a2c2200bc0571611001e0038add006200dc2e48b13058e113400b83d5020a09642a9826513662c2c011804b0c1a1ddc587404b800e2c4c018801714ce2c4200bc5c915ba001c58982c7037a008c5ec804b00d2003c0af8a2f060e015405a852f16222c6439f801680d3001c5898add06fe172416381bd042e00c44d98b0b09f203fc27d8553006e22a40118bd9149e055c31186f50cee1e34584404b95ba0dfc003803113662c2c2e48b13058e06f40118069001e2b741b58b15006e001c01889b3161622a42e48b13058e06f4226802317b20c1c2978ac315922c6439f814f0096003c58982c7037a11342a08265145e26fc01781050122244c1eb404b80aa2c44155885b00be012a034c21709f213ec2a980ff0262183423c8b19162217542198035060a058457c405f84c60e4458440558046001c1118037006226cc5858bd900aa23d445140558fd214da025c18f166d00c62e48add000e2c4c16381bd00460bc417c82e31622012c018853714c22c22025cb130f7a0bec16380a902be267458c84e50e7e1fda01bc5c915ba001c5898023006e043c02582f105c62c44018853714c22c22018cb13058e06f43de8b0b0aa2013c018816909a60154119809503750156589844d117e017c021823c8097043c01b80c5000e2c4c2268023058e26cc5858055009613ec07f832b0676154c16d860d162101560038b13018a02b42e48add000e2c4c16381bd01021cfc58c844d158601a40178ac3006e001c589844d058e01545ec8069016a030456e85c90e4625dc3e840c1937e243c41c40ad828e2c52040cadd000e26cc585810f006e2c4c01185c90102154c29d854d00d202b43068777161d02b62978b13058e)) (q (ReplayFast.packedGroup 6 0x2c6423b803f163201245858045004200742dd818a80930044588805d006223bc58787e903ed01160088b1100ba00c40398045009200fc58c8b17161e2004130805700be2f0c126827d02490126022803f16322c5c587880100222c4402e803111de2c243b585a914c20f9c2a884931402280c49580d70d36013c0b9807d162e2c3c400805d00222c4401885a914021dac501869b08aa124c2a88007049a0124291407d81f22054182407396161194584404982c6245c0a4821a808b2c5c062403f961e01740188aa9161100c60188b17007b22d43a7403180222c4402e8b0914c22c5c587876b092a2c4c5858455007a2c6423b803f162e2c3c5858b1308aa00f458c8477161a22644008157000e05ec5e8819500622c5c5878b0d10022c2c003805d02ae05ec5e8816f113206540bb817f027200445888b1308aa00f458c84770092008c5848a610ed6125406285bb058e148c2e784d50a9a14441e881031496023c0a380ff14a20c0c3f2877104a2278a018ceb30b760b1c01884d507d6279458a403f838601f42a984e30bf100f658b8b0f161a2004584876b018a001c589819901622c542178576806300447258e6316122c5c69c80491b022c3c02e876b1616185401888111b2a2c3401e8a31162637046a58b1102b200fc28587cf0486030c15486ff0dde05d476e895f05aa211c6648cb31e62200401180c5043e1b6475d892916da01cc35886ad1d3a10bc04587f9008901f65858011162201745848a61162e2c3c3b5849503862c4c01f8455161a226440080c5000e012416388b500fa01740088b110b7605bc3a485cf09022c6203ec4230d1a028c10e825b00fa088c501869f0efa2d2c0a98a510aca12a203ecb17161e2c34400805d16121dac062803f162611545858899000e108c051821d03020044588802302ae298424a848117821f8c10c8b190c62057402287c7060605b201fc05d00222c4458b8b0f16162c345848ae31002055c530876b092a2c4c03e82cf0d361b141238a7f08561a7c49a8b190b760b1c3c3803e8097093444d8455018a013c4574045961a2c5c0b0801116222c3c3bb80c51626115423b80490b2e15dc086804505ea0bec597804b0fd2030203ecb0f0eee1f6c12b40738e0e0d9c38e4049961a118c58440458ad615b43ca4011961e00444008b0c80231efc0228b1700ba10cc58780490b2e02cc584876b025a22040fa8703114a04844d680d108ee2c4c55485a90ace110407e826d025e01f45ca807300ba2c3c096804901662c240fa88a50d7e26b458984410b2e2aa43b588810e06048423b80fd038e23cc126800d001e0044201407380e62c5c587805d025a01240598b0903ea1afc4d68b13155211dc3b588f3049a22043818597029e23840d3407380e60a6c17480d912a2131c3258a5304a2138408f407380e6085a03ecb17161e04b40248b090b2e1dac44087030242068a039c07d00e504be2ed8592825b2c5c0968433047d04b658b8b0f00ba01240598b09008a0bc450680c505d20bbc23b80fb165e165c21989c9030e00743fc81cb04de01fc097812d10fe053c25481a7026e21940d1418788ee03ec2cb8433030d063623b80fb0b2e10cc06288d5135e061e0c6885b0612053c075807f10fd048658b84330afe077c0c340b38242012423b805d016601fc0428b0b16122c5c58787770b2e011421989ad16262aa407d81fb1402280c06b88d510b6053c43f823e83f72c2c58b8b0f0eee10cc2e3823e830f07742bc8b9e82432c5c06240b3830e2c2458b8b0f00ba2c2c3bb80490b2e01142198477016601240c38b0b0b2e011458b857f071a08340a78a1502c22c32059c0b305e20b8c17785c7141a2c4c5978a01140603ec0fb820d01ae129c0a7876d038e03ba059c1871616012423b8b17161e165c1db804508662c340038161113203140cc80ef0ff2221c2bb841b01f6048459785df16c208444e4814f01660cc450a897300f2097433d4187962e15ec024c05d161e2c644d68b1315522c22022cb1700ba10cc5878049008a2ab454e8b43076e29bc02b8b09163209ec50684af0e660592024cb0904ea07ec0a98049162e01740628b0f15522c642cb825f0ed610cc2538b790882141456584c51556280c06b80fb16c6138c1828b0d15f2008c1848b0b0aee0344223897280932c5c02e80c5161e2aa458c859704be09843b58263086611dc14681a7098609ec14d8187162e03142cb825f04c22c3c3b5826300322c34400802307ee118c0c48b0b049a2a1c06880490f322cbc223820e830f063411e814104762c6423b84c304f60a3458b80c508662c3c45286d70db6199c114818701a2116458585c70aed08ee02b849d153e2aac2e5847f161608a406881868453111c1f8836083f7017458b8b0f04ea2aa458c85970ed6098c219823b00ba2c5c587827515522c643b582630866129c0fd8b0d00ba2c5c587876b04c620240c48aa91632165c253847701f6071c02f824d1406088c52b8a5f076e097c1308023113a22441408b0b157a034459382290f32131c14d828683f707ec405814103121c0c11e8477031a2c3401184ab161507ee02e8a5714be129c58b8b0f04ea2aa458c83b70b2e097c130876b04c6014c23b80fb04fe2a7c54d8abd00be06242e58a47049a07ec58581c701a22c344488b270452) (ReplayFast.packedGroup 6 0x1c425e86c70d8a24dc1788146805b227c52d84cb03be07745688473059e2c343628263126e09cc00088f5142a2c42015c8ff06f200b401580e880232c540088b15161e026458680c501160a6c26581df03ba008c4448b130b5a2c4444382dc802305245848b15161e02645868463018a166c0458375085e0a6c3b58071097a008c0be87fd053a2c24587876b162a0264586859b018a022c1ba842f0536118c03884bd004605f412f82630bbe176c69c88471966090c10486b91992020c1618dc1169e0acc30a831f0dc63b747988e9f135a28fc5888e4b05e226742d680f703562464731812f118220441a98a1114163c7c7a18010853b2c4c029820485372c3c5848b15162e10bc1ba8b0d01c30a7c2fe4099961a0a6c58a8b0b008e166c0458b09161e1dac58b842f06ea0a1c1d1829d097a17f43fc80ef014a32cc51a80e10996077c0ee83a501310a7658a8b0b008e022c2cd8b17085e0dd41d18287161a0a6c5848b0f053e32cc14e826310be1fe407780a5146a03840ef81dd074a026214ecb15162e0dd42178b0d16122c3c3b582a70d8e1b140c487610ffa0bc4029829c854f2c2c0238d4d1a72090c6c08d95162e0a1c09f821f1b822d3c1598b09161a32cc2e282090f1e1d943718b15085e3b7414d8b0f0ed63a7c117870f0dfa1f141538b1716122c542178375161e28fc17d82f5048e2cbc34542a7962639840f385d313961a14798872712be07d416a86890e5e0edc11e8f1f091608ea04ccdc11616011c6a68d39048636046ca8b17050e04fc5a78e9f16122c342e282090f1e1d9458f86a50dfa1f1410f82b30dc63b74587876b162a211c4448b131cc2079c2e989eb13961a1479889f70d361c9c0fa8cc901310a7e3b586c304ee1b04589876105e228fa14eca3f1625038658a859b01160e8c0708acc8537031458b4291925e095c2f686ec851f3a7c58a8f3108160042146c8f316ba1fe2142cf2116323a7c58a825b050906e617888ef03710a1e58a808b0b360dd421780e0850b1c9c34287a284071b3c3c440318b4e1fe407788b9006101fe03f80c901d501e6064807884031e3c3b2407180e20e7a0fbc20304020b420f9c94d13c207da0f6c1ed03e61c520edc1ed03b60a9a140c2630dbe03ba13fc6710e5d00463ac80110509029e3d784d70ac6029a139c2730855061652d818484fb162c58b427986ca2c3a13ac5e30bca2c6a055c89d015505a63b181688123166c048426d8cca2c3a043c021010d099e39d808e83af2c340eb8b1a80d301a458d40db8702004406d4265800e100212ec5b9002227a212dc74703cd005e0238016840f1f3c39840fb8f3e079a061c0c3161903b607682f1070e2c44219823e81db081458c859714fa1dac5258831040e0e1c588843301f60e040e1815701960bbc01a8aff0996008c076412d8a8e04b212bc297125e2f7a096c12d128109564778a611495094649685f28453001c114423b94ca08b638281db0e2607b60f6822c8453040c200421f9616011c3ae42119616011c6c0879083db09e400881ec841f2c6c405867e807f00fc58d419983322c6a00dc01b163508361328b1a8123024458d4007800e2c6a0fdc0110dcd027604e8b1a83f312e458d41f7861e2c6a0a6c011029907d600883fe83e700440f941db802209520acc1591635072e1ef8b1a838f283458d41c380220f620d1c01117d505060a08b1a82c3058458d419595522c6a0c5c011100d061e008886882e7219c58d416d95da2c6a0aec9671635055e0088bbe8293004420e413780221602097c0110b1d04b65ab8b1a825700444d14125802211aa090cae31635047e22b8b1a82071f6c58d40ff911a2c6a07ec499163503664528b1a819f00442c240c187922c6a059ca01163502c655e8b1a814725c458d408f93ea2c6a03eca03163501762328b0880af2c3c5d4833e80932c5c176843305e6011658b826706a900fe55f8a5f110618e2018c5a71141004602289f51632165c586805d008a280c5008aab00222c440188b17161e00fc584876b070e1a6c4e08b0a807f2c3401f8463161100fe586805d008a280c5008aab092600c40088b11162e2c3c02b856f16121dac1c383e701ae031434d8b0b0aa601242bc857f0cb22c5c068804513ea2c6427284e30df200fc13081f8809313640b1804513ea2c640248045155600741f28117008200fc07c824d00bd012654a821a807f0c1458b803f00922c5202bc04513ea2c640088b1100ae054427284a90fd2027c584801100ba2c3c588803111de07dc585804509261dac2aa838e80af017402289f516320044588803111de2c3c02b87e903ee01ac58540739b822c3c5848d390ed6035c34d850a80d716ec54a4057961a01145018a0115562c5c587821b00d6008c02b805f018a2c2c4cb824d055901ae10d804513ea2c645018a0115562c5c03586f9007d01ae58a8375161e2c54035842f01162c244ed876b01ae076a01fc05d025636046ca8b0d008a27d458c840b1e42280c5008aab1e6200fc01880111c962c4458b8b0f1b823b745848d390ed60e1c06b80cf0d3635340de8cb30f9233242858b4f0da20ae418286fd0e5e1cc42e18717091a0d641b1895f0e0a29943898603045a1bec7a287f1130a3a74024c08b065101160088b1100ba00c44778b0f0f822c2201fcb0d007e)))) (q (q (ReplayFast.packedGroup 6 0x26b47308731017a1cc4249843300220d640f38e9d0d1600545978086817b272c4af848d046e08ea04bc02516322c2413b876b097a043203dc55b024e090203acb17070204ac2488767091e152c0ef807a80c726140a34025804a2c5c06284ab00ea398c0128063162626b47258b171b822c245868099110a34e466481011b0236543c78a2310223cc412186b9052e2d3c518892f138a3b74008861b0d4a1a9c24680bd16122c340318b1700ea004458989ad16222c2c5308085022a1dac46682c9017e06fc2178283070216ec04b8201034209cc0ce89b702ee05fc33340bf961226b45888a61162e031400881b705e2091c0a589fb14220e6c57c40bd9e420d8c034895f00ce02fc1ac8e9d04b501e658486ab0bf901d60318b1716122c3403a8025162e03142554075961603b2031c02500c62c5c03a8065022a2c24010801f161a0ddc03c84ab161501e61c3802304de2c42031cb0d1a72090c0128cc902021ae448d80751966020c4298e6300ca0b0c08a8b0907f60894047837701323c844428085162e3b7408e82b3138a370415c890d095602640088b0b1a961854011850b0652081c4e58e9d0226096c031407596121dac0088881161a0ddc0038549016601f45bf4065818a2c5a012c025161200d4586406386c6080a01ac01106ee001c07e81030a9100965868063006a198c58b8dc1110a365469c824316122edc6c080c70fbe2d3c3298cb3041224bc3c78a230dc62e5401a8597010a226c0318edd1e621dac1fd82250022062c226806709962b44394839501ba2e1436286c7085a108474e86a104c62c4472581bf0136082c530806501e600e403a8e63102200942a983d10aa2066c289836916060292012cb95031609641388025096a15d203acb1114c209441bd406580ca01d41004035962e0214584876b00f210cc05e8b950316070c2658729006a2f845c240bd962e11dc0954079962e11dc0958b1316122c4472587bf1b02398458b8d950b2e226c76e8dc11e6234e45ca83870ca63534659805f0b8a204403c84cb02ad01e60088e611b82221469c82430f7e360406387df169e392c5188b13162217b40618385034a06cc58488ef0f821eac530876b044a2d745c2829504c61b140dd8513163e3c843528363176a01a435486ce80c711dc58b8b090ed6085c2658b0d038e02140ef81dd10fe1ef45888b130256177c2ed8569082e101c5c2838704c62f8458580ef00c6009c4888079017a149210bc477162e04dc58b8b95031508163d980a480ef1a6c586406780ce01dc100c3810b760b1c22683e0811f00440478963010101a658c8f2100d1071e440826c80f30c5c03c8216833f2a24069819e81cb00444e789cd0bea3b7439580e502e106ae04d8112821f34e41218b0917e6117c307810f199106960d9848c82fb1914116417190222c0c05d81fa821f043c17541059cf2240c73c8901020905b608086bd04110566380872a82ab119c4f6811282932c4c163844d04e200bc25b408d9a962c2c285808d0d49039e18980e6828f3cc40fa412f99922e7442981611a99047e4bd89870c3d03a64be898b0c3d03063bb837c80b33acc589872f0e2e3aec02c40a596323c8420581fa8017002c3a28b0d0e8632cc4b78cc880d3102c11d4057974a2c5a018c70516da047c0f6802d9e4210ea015cb091a721d7c02b40178b8a0c345ce4011805a2c4c0088b191612005c1c381a51621005e6ca806919662c2458680991b02004458c802d1cc2353400b8dc100be20440d28e4a802f3704586802b005a39845858d39048601a465982090d7226e46ca8b09013236043c78d4d0b8a005c02f890d1d3e0aec061838500223c8458c8edd051e05540184099808e05c45854069961a00ac003802d1626004458c8b09161e17f41bb80d9135216a456f8b10805700b47308b1300223c8458c8d3904862c2458a8dc1162e3b741ba802b0bda23bc1c38b0b1a9a087c0238d81050e0edc3eb8e4b04f62c346ca82a9027e1bb45a78a31051e204402f8cb310761b6c2fe405f9a722c2410485c5040100c600889cb050900b6018809900222c640c58b17162a00c404c802d085e077c0ee818280632c5c0088b1901322c2458a803116161c941518b0f0ed6017c0608b0c80bf2c3c0188b0b00222c6458a8b1701321c94151808b0b4e10bc1d1802d161a01a4025837700be0292060cb0f00d2012c0b640a58ff22d9a018cb09006205c4586403180222c6404c8adf16222c5458b872505462c24016842f014a0564587882d0f82124c586808b163201a40908263006102965848159162e2c540458011163205441828b0d0652098c0904099962e0dac58a40559a72090c6c080c71612370434d80d7199232cc42382390572020c395805480e30a4414b847b0d2100b658b80c480570edc5884011802200ac58481c7161d00ae5868b1500562c5c47a88f70022023c00380c10a4220b2015c02b16262c445848011161e071c1788b15087a00b44bb8a3e805b0044587808f04ca2c32015c011161206545874011962e0a6c04c8b0f16122c540458011005608144f588fb11fa2f94451402b962600b40a48b0d162a022c1ba842f0b360e8c143829b161e2c243b5846300e203342088417097a00ac052407185362c242318011162a166c0458375085e02645878a5b0ed6) (q (ReplayFast.packedGroup 6 0x398476e80111622392c2f6837b03aa05c2037c24d11360ab2033cb1908ee20541e9867880cb2c6423b85970b76033a031c76b161101565848bf308be332413c8cb280a71c3422d81da808f03145d140419626000474e81871dba0044397806280772c3c3b585d313d62cf44fb88fd17c500a669c824316122c446e08b0f00be32cc4e881c1038e190c664860f0efd003658788830c45000658480471622061c4778b0f000200343b5842514c203041f38b0b0aa6022c2cd842f0b7608fc0d18b2f01aa1eb405b80a10c2500060c38047162223bc0068b0f0ed610945868a610116166c00a8375085e031408b802701822c2c06880410b7608fc22881a3083e132c59780010f5a02dc1d483e30052004458789750d2a0a0434d841301f100a658c81230f32226c12f828c804f00e431b80f0801f2c44530862b0a5602b2006c375085e00340138354801b2c3c0c3801500522c243b58b1908ee032c0238b1111de022c2cd8011085e2f84029826104be00ec587842f030e004400a859b008e2c4447780cb00522c6423b800d06ea003c2f887bf00a6022c5848be10bda39846e08e4b1b2a34e412180c305521bb46c080c7084e1dac7908b0d1e623b74071811719662c0410487df0f1e2d3c5118a31102206cc0d2836300d2257c1ac86a903161cbc26586a5170a08ba01dc0f105ce274405c883b0a56054c13d894b0986094c2628133114214cc01d806f0a6a07340e981d080a72c24588808b01d603d417389d11076045c0a9827b04a62282014c0471622061c58785ad161623bc586842f01a22c243b5842504ee276409585bb047e176c013802915f21b2c42b4051961e0b245f1404780a2011c17482ef165e061c587868b0ba62c22023c04716310146062837508661084228404785de070a022cb0b0ebe2fcc563822a80433604044813080272c5c1718551002a00445868007018a152424982c7089a10b440a8bf705b6138c15084a1075a0b7a001c015162e00444a6800316260b8c2a881931212086c58684091029000e008894d16122ffc58b8433002a0654010805500ca2c341bb800708120a2426e81a7029e0144008894d161a10240108b09032a0ddc0038289034e053c26e80a900fa02cc0018bff162e10cc00a800d002601141bb8b17002225343918b1905562c4c5888bff08662c3406280a9016608f4584812d013a011c5854045808a07bc198830901ae01fa028c05310fe014410d4055961200d4586402180ce2c2401a8b0c80072c240ca8011129a2ffc00a825514c216a42a98493004212dc00180670f562dbc10780548043205458b857b0866008414c876d161a0ddc14481a702a6093c11e821b06620c2c0284067802a12dc5ff8b170866019411e817311c10156586800706ee13c40f940538866011e11e8117008205cc07c4025961a011c6c08d390486031c0128cb304120a5c584876b0aa609545888e4d14ba15447308b650a9e14f476e8b17002a0ddc029800706ee2c243b5855304aa2c4458b8433002a0a240d384dd029e086c0c285110af612841e783c517dd014e75983471d3a014c00380110a9201f40598a5d008e3c8449d815109ba04242d18b5b00a9014e06986ed162e0d1c74e8eb3008e3604790840b1e623b7400a821b033e0e6415f81af146214b4402815880a312841e28354804b2c243b5855304aa2c4401284a70882155403e814100a50096584876b0aa609545888b650a9e14f400a8399043605444f781090a5e167c2d185af004a057458640258a9e14f43b58b17002201940b988c3088e042c0288b0d06ee001c040861f01b2028c0e54021800e2c3200fc70915f1006608989ed065d00560128b19002a023c5864015961a2c243b58025163200545888b1700321efc00f8b1300ce0b242dd8381058e008403a8b2d14b61ffc3fe8b9902ce08d449a85cd161501d604282c9002201dc0c489f90429008626581df03ba01dc13e8b0d13f21ccc2b889aa803f006400a8b1116121dac0128b19059227ac3d58be31619006600a8b17018a2c440128b19003216b42558b0a803334e41218cc902021ae408a8edd002a2c44584876b004a2c641648b171b82392c5898e63003e398c5898b171b82392c69c82431992040435c82c30552031408a8edd16222c243b5802516323cc478f891b002206fc4e881b71966091c17a82fb01062d3c4e287bf1a72090c08086b9123632cc0418b4f002206fc5848a5b07f6089400c82b9010a218459782810072065c245836902e21a2c74e401f803e2c242318b0c803f360412b8021018a004458888cd14b610bc1ba81b7105a007a010c021196601e458640219d3a370469c82431992040435c8d81052e2d3c0628f311e3e2c64584891b07f6006400882b9017606ac2558b0b1a961854266853101f60d640fd81f5028a261200fc14b15e618ea00acb1700ea10cc2ef85db172a2c340438015012e02142198b09004a2c6452d876b044a008400f8019019a01ec27984bb0916174c5248b1305e2111204bc0bd012e031205ecb131359005600a8b131359021e0128b1901c22c2200ac8851b2a34e41218b09161a02646c080c70fbe030c6e08b4f056610cc0128f1f16321dac48d80110ba627ac13b89f71e6232cc104878f14461b8c00a8cc9132e031425e810c802b18043528edd0dfa) (ReplayFast.packedGroup 6 0x3324598800b1b02031c6e08039169e0a5c69c81008073007c58c8b0f030e005425b8b950016006423b800d005215442fc4029908e33246e082b91966007c58c8b0b15fe062a006c0011cc6392c5188dc11b2a332459880c305521bfc5ca8d81003e3c8458c8187161e3cc400c8edd002a0044408809b091a0d8c034895f06b22c0c18d80d308e21a94028855703162c2c57f8cb280172c342318b0880032c343df8dc11c96061c69c82431b02031c00582a9003e2c645878b111b2a004400685f700721ff41118b09084e29840008e9d11de11dc79880191dba00541c0812b03160e1c1dc81df018a2c2c6a681bd1256060c0358b4f0a5610e437c80290dfe32cc02d809b0b8a0812006cb0f00721ff41118143030e004458484271622298469c80011d3a23bc00f8b1908ee018c7988e4b00323b7400a8dc107020b1c2dd80db0076177c3df8387077207640628d8116163534108821f00aa154c4958a79031601ac40a849f055226e42958d9503be1be4014804b09be2d3c65981830dc6026c00683f90b8a10e40528b1f00b60a2a01dc3810032113444a801f163211dc09b8061169500e65848187161e2c442dd8019089a0b1c1c08a6111de007c58c847700c600442cb812b031609741c383b903be07742b38b0b0aa624ac06281c50306013c24f87190872137c0f1865d03522f8a017cd810ce60ae4408832101f5002e15b800b1b01007e00f804105e2014c5888381030e01045b482f10072007c58785bb003211341638015005e15441968051036200ec269402f961e061c3bb8b11070201045b485db0bbe23dc47a82f10072360400f8e630b76006422682c71e62392c76e8015002237043c88b0d123a06845a480c5004632cc0dc845f1d3a0a5c12b8b4f146236543c785bf005e370400c80411622061c5878b0d0eee23dc47a80c503723a7400f8e631c9600e46c08791169232cc22f8297169e28c41788d950f1e16fc12b8381089a1084214843903422da42ed85df0022233452c8f311dba154c29d89c3167620140bb817f144612c44088557141e282424686a51e3e3d0c1b1831b02f900be0a4833d005e011c78f8037169a15c42b18a23102212341b1822d14ca257c1ac87b51606034c08280a702ca027c109866c80a72c2c4d9404789b61ebc01d4041961a007c2dd8019058e01045858551009a014c064876718061ebc0234053803e0104585804d0032037c1c08053030e2c3c58580190aa200e402880470bf2124c5538b0880a7099c0c78b0880a315442dd82c71426058c2b880a6808f061c587801f1616006400a82c7089a154401d80df0f7a22d2020c187161e2c4452c86950072360400f8e630b76006422682c707023cc47258015002237043bb853701ee22641648b3d04ce154c53a8a7b09461ebc069803b05ea105c17d8b2f0082061c5888a59161e1ddc1648695008e01444cb81691611011e5878187002a2c4407b8019058e16ec3bb8b3d0aa61ebc00f8dc11c9600444668a590dba32cc2b080391b02031c16182a9089e098c06983810a6e099c2ed85df0946398c7988edd1992211c45a8245074e1d3c4fd89b91a960ae40458b4f10223a7451881b3034a2c0c1ac81f5130a19a45724041824a062c31184e91d3a3c7c48e899702b633244b0862b166236541d380b5018e1e3c14b8257003a0fd45a680e480771a5c19e4039961a118c584401f830e2c3c5888019070216b458580df0aa20b1c00880c5116a060c3de811080332c240328b0d1626061c0088b0f0ed6006444d82770ba627ac01d89f717c6265c5f381390c9201b4118803900822784350801e8083019c3df8d811b822c4c0c3801900ca2c3401d8a7d0422025400889b9169e000474e8d9504ee32cc6a68b0f0ed6174c4fb89eb17c6017c15d8e610f5639345188811091a34e42e28b111e623b7475987b5029a073c0fa40198082370403387bf1b02332459880c713722d3c04a81871b2a1e3c0328b1300023a747308edd00222e34023843308722c4472581e5084e041c02d8f310bda28c46598a2302560064117881108ee1a945818f1f0e5e0d641b1898504661fc45b68052808301bc6a68b0b1b82019c3df8d8119922cc406389b9169e0254062818700ca296c6ca878f161a2c4c0008e9d1cc22c3c76e801500222e542ef85db04ee174c65984931e621d5c11787650576243403a80410b76370403387bf1b022cc406389b9169e2c4c0008e9d05763cc404a80c5108e019458781871dba00540088dab0e1624ec2d887d510ae01dc0fd8f1f031607ac0f489fa80831a940f389cb06b212344af804105aa10cc11e81e1169a0bbc11681c30d6d01de65987bf0cd2079a03ac047162501be0328a5b162629f40378047077101be0378493025501be0c38b13018a019452d8b0f0ed6057a033c067030e01945848b0d04ee2c4a033ccb308bd0196584806509960314587818700c62c645868b13002a011c0768b0b00d6019c10d806f11e632cc22f81870f7e2c64587806300ca132c58680c516262c240768b0b002a01ac0238067043601bc4798cb31a9a36546c08dc100be2c64587838100ca132c031862311e6098c03a818d03c101d65878b090f7e2c640c3806300ca132c3118877001a37045898b0d01da08444dc8b4f1b02025402381d908163cc479080011d3a))) (q (q (ReplayFast.packedGroup 6 0x1cbc1498043006e02ba00ac015027601b200ac011162a2c340038b0f007600a40208013027a01b2009c0051a960034587803500222c54000800f1622392c6e08cc916623604063804513722d3c74e809b125e1b8c0aa8b0d1616015458b875f04ea32cc003803b14c220dc43b8f211dba0d8c2f682e1113218544238d95043218c4315894307560d5c4938e611a72252440980ab00e6021c40881b512be0164033400f96161d7c5868b17018a00ec003843310ba2bc440b8275004600a4249852f02f100360088b15161a2c3c01d800700f100165878011162a00040048e61006a33245988d81018e3a7476e8b0d007637040038d39020226e404a8b4f057605540068d4d134e3cc4205800f08ea2c3c58b80c50076001c219885d000a018c01480230111003e5888e4b0bda2044581801712be0b540018013162236040008011162a00d458b8dc11b2a2c3404188ef084e2c7c35284970e16016c58084b30606045c0074013962e031476e898508a21b343cd8392801b004458a8b0d000a004458a8d81161e00040048dc1006a332459880c71a72040404a8e9d13722d3c15d8155108e3b74586803b000e32cc33481e7002e257c16a854308162c5c0628edd1e62000c4c284510f361cbc219823d009212dc14c4005961e220401d80070ed6012c02784e880071c145b681ed00f200b2000c0111d3a2c5401a8cc91662211c5878edd161a00ec6e080071b2a02143b5805316323c8479880990392012c2058d810d7226e4497807b169e035c65980011622392c37f80030bee001404d81ab06c601944af8017063600342328d4d0cd100366e0803519922cc45868b0f03921ae44dc8b4f00223a740008e4b000a026c76e8f31010a3c8458c840b162a365404c8d810ed600ec0038053009601ec06b8b11125e1bfc00185f703560d8c032895f002e2c4c731800d1a72020a002cb0f006a33244238011161a02646e0876b0076001c58a8053009601ec06b8cb30571000e6598f211632211c6648dc105723acc2058f311dba370404d803302aa09241b18d4d00ca0e1c4af8e630f690006587876b161a00ec0038011162a014c025807b01ae370401a8cc91662072435c89b9169e124c04c8d81125e36543c780851632102c7988f21002a3a7458b80c5086608f425b8003044e24ec26e8a230a5e0a24371804d1d6625dc3908005162612b42c3881500020092002c0010269000e5878b0d010a2c6400a8b17086600d4062876b0076001c0088b1500a6012c03d80d7013208f425b8cb31b82332459881c90d7226e45a784931b0224bc7908e9d108e3b746ca80d3043600141fa83990a5a34e415c86010dc6006c726830b062a039c08c811b004e004c0018e611d6601c2013cb0f162e10cc062823d002a086c002801b1c9a021458c82a1096e00ec585802300ba2c4c1ee82bd16560fcc2ff401b961e021458c840b1e623c8476e8dc100d2026c0d58eb306c6000c032808d012e257a008cb0f162e0314586803b000e10bc0088b17018a015a008c011010a1dac029804b1632124c03d80d70122006c152823d09ba2cca00dcb0f000e00ec008807f0102014c035805f007e2c4c00d8b0f0076001c008808100fe014c035805f007e2c4c025809d008e08845888a610122022c0428b190926005458b842f018a0dac0dc81830c76053c0138117114100fe5888a6100222c3c0288001007d01463b5803b04aa23bc5398a790cba07dc4a28b26806b2c345878035013e2c545878b0d0076001c028805380fa012a028cb0f161a00ec028813d0ed21a6a028cb15161a014c587807700a1027e58b842f06d6206204ec26b1621025e18d8016811f2c3400382250f020602044c52f02f1021e48c8eb316162c243af86151a72352c3e287b502ea005c73185b1003209a418d40138002004c1bb8b0c800700040014035800200d2042c001011d020e000812e8103000408f407f800203a2038c00100e101f6000807c80f70004059407980020662018c001006101de00082288037000400d407580020832037c00103ad01b600081f0800f0004003406b800207e2019c001006501a600087a480cf00041ae406580020d7a031c0010c490186000816080bf00044c4405580020482029c00101fd014600080fc809f000406c404d8002187a025c0010a91011e0008b6e80830004058403d8002028a01dc00106ed00e6000894c8053187c000c001162d007e58980370892201200ec95d0cfa040200cc1ad095a1acc54087ca802f0d643428b1480173654334800a801b36043c787650261002e7258d8115ca11c413f4001803226b40008b0d161e002c44d80630c8e2c22000c001003e2c640c38b0f003200542cb800d0aa20e04026815702920bd4597400d916a2c2c58486151a7200047318e4b1b82061c587801f163200346c08d4b0f2226e45a78a3104ae36543c78597161a002c44d847700c63cc400c8edd002a00441c082c70b76055c32083bf03ba2b4465988890dea005c2ca8e9d0f8e00840b584ad014900360058b0d030e2c3c588801500222c245308d39021e08246a68cb302da071c31b861d1239002e00f8b190032002c74e8375142e0bec1b98b2f0315002e00f8b1908ee04ac0058d811b8236546648b31172a00e400e800d000200f2006cd4b027e2d3c014800c8073) (ReplayFast.packedGroup 5 0x2c62000c00100223a7458a8d95006a332459880c3161e211c76e8b0d0076370400380051626398c00e80090d7226e45858d4b169e0acc30a86e3017605540068f310816003c5878b17161a00040088b15000a2c4c0048b0b0ebe09d465985e10a82102c79880351b823324598801d0d7226e45a7803b1b2a030c15986e31d3a398c05d8155001a06446c086151a96115417c88471dba001c69c866901f6005c4af82d500062614163800b086e0d1400f400f9336392c0158021002e257c16a8003130a002c0308cb2801b02645864005961a02640088b15161a001c587803b006a33244238e9d000236040028dc11662031c02289b9169e00340078e4b0096005458588990ebe23cc6598d4b092601d40098f211dba24bc371809b02aa0d8c5888d951e62102c00c817b00de05bc00d80111d3a026c01a88471992370400b86690635006e4af80311486006c5868b0b113206b458b80c500760be422a879d0a820e84094808f10920f0c10e401b9cc200bc00589848033004458a8b0d000e2c3c01d8047009500566ca8035199200440008005161637045988d81018e2c3c02289b9169e24bc371800d162a003c0098b0d1622112c6598d4b0492102c00a8f311e422c3c76e8b151d3a392c04d815506c62c444238dc112ee00e43ce8eb31cc21ed4017895f1d76092c01840158aae3cc447886311e423b7474e8e4b013605541b1875f00760b8444c800700aa00a443b8a61008218ac1d5894912860064055835710263acc49386a502ea170c02c895f0005004e0068f21161e3b740088b151b8200d46648b311b02031c0028045125e26e45a786e31d3a00040078e4b013605541b18b1116161d7c586803b05c22c5c06280071b2a205c13a8cb30aae005401c851f1d6606fc00d863111e2004c1e681fd03fe156479885f502ea102c352895f0e72000a00acb0f162e2c34000800516161d7c13a8cb300222c5401a800d001e392c6a58e9d108e33246e080150cd20c6a00acb0f1dba370401a8cc9166236040638005008a26e45a780111d3a2c54000800d001e392c04d801712be00540df8b17161a2c2c3af82751966001c01d88171e4224bc371815506c62c4430a8d4b108e3654798840b0062161c521898500b634e4149401b807a011a009c13b027204f40094015961a001c587803b002a2c340028b0b161e00ec0118035162e00043af8275018a0434659800700222c5444c82950bc22e2c0068f211dba37046648b311b02031c022892f13722d3c3718e9d001e392c04d815506c618546a58191108e36540bd806f1e6205bc2058d390cd20c6c00b895f000614344c2809308a2)) (q (ReplayFast.packedGroup 1 0xec02588471992370400180051a9a22644798cb30571001658782491102013c27440038ebe353469c8b9c80032c3c0088b15161a00ec003800100f2) (ReplayFast.packedGroup 0 0x2c240008011162a00d45868dc11b2a02640e48d810f1e1d9404c8007161e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000000000000000000000800080000004601000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000000000000000000000800080000004601000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000000000000000000000800080000004601000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 44, 53, 54, 58, 87, 103, 218, 230, 235, 250] 0x4000840040000000000000000000000000000800080000004601000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)

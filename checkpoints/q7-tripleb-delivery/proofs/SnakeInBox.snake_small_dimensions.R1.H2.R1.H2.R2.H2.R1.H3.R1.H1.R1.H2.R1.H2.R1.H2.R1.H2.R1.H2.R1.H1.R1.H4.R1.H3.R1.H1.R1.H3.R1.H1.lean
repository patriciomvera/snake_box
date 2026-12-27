import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1298a2)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1318b2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd1d9c244)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x140850)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf8dea25a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13c8c8)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16629c51883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13a844)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13e675282)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f73ec)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe3dc024e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xecdd2254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c5d89b)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13583a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe0dba372)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15623445883) (leaf 0x141e7c284)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcdd94242)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5388)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1468dc)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x11a804)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4581300)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d653278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b268)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x146685286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x142854)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x130830)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x128820)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14ce92522)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb7d68236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x109e0c264)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124818)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc7d8830e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e8cc)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2043e)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b514)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5a034)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12964b276)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x122814)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x150e9a28c)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x139e6c280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7506a)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f2fc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12c651278)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f677282)) (leaf 0x2023c4768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe45c124e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14c691520)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb6d66234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11361f26a)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a512)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x10d197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb224a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d284)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x118e2a26c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc638a)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x14fe9828c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12a824)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x11f80e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13d84a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec4e89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c268)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x144858)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbdd742e6)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14167b284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x101dfc260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x121892)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x122e3e272)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114621440)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x149e8c516)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5d03a)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x101153) (leaf 0xf7de825a)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x10416f) (leaf 0x12a64d276)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c629451883) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x143856)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e003fe)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd0d9a244)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc838e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1478de)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105603262)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1408d0)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x12be50278)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110619430)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x145683504)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13ee76282)) (leaf 0x2023c4768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xffdf825e)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14c69128a)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xed5d3254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6565234)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139842)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220430841) (leaf 0x13be70280)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1358ba)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x12781e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xce595242)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14f69728c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12de54278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11161b434)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x146685508)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1428d4)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x121812)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c678cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1288a0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c416)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x124898)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13d673282)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc8589310)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x5b036)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf75e725a)) (leaf 0x3943a86d0cc1963084504a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10116f) (leaf 0x129e4c276)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x103e00260)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14785e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12ce52278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110e1a432)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x10e18d) (leaf 0x145e84506)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x125643274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f6774ec)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11b806)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2026a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14968b288)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5602c)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12d82a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227448821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14267d4f8)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c7250)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x15069928c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12a8a4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11f637270)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13b66f280)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x11f88e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11d80a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)) (leaf 0x1f63d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762744c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xda19426845)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13de744e6)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xff5f725e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x114e2226a)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1458da)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13c848)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x15629c51883) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x131832)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11b62f26e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x129822)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x152e9e28e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c72740ce3b163539fe71d8b189cfb38ec58b4e179c2e28d273dce17146539e670b8a309cef385c5174e759c2e28b270fce1f144d39ce70f8a249ce3387c5114e6f9c3e2882736ce1f143d388e7118a0a9cd7388c5044e699c46281a733ce23140939967118a029cc738e44fd4e619c42268a72fce2113413976710899e9cb738844ce4e599c5a2602713ce2712e1395e713896e9c5338a44b14e1d9c522582719c9531c6638744a24e559c662502729c8310865394641684169c9f20b41e24e4d90560792725c82b020939260f1860b1081391e42187fb0c3a1d82722c27704c9390e1958337108613542924e41894e12a44294e3f9bf2102433983fe9c7b034441a4e3b962637f458a4d4d80be016a70cc1f519c207f2709c97912f6385620988389c4727fc6fd8a009c3f286c50e8e1b89c2138c41d81111085385e5148e031455389622f8095107938de4f589e9137a22144df4e3193a603044ea4e399c7227944e989d51c5638e47178e2113ca38c44c989a3136a38e47108e2d13ca38c44f389cb139a26f44df89b1134238dc4c84e2b934e220c4d44e3193aa274c4c48875131538e671c8e311c42269471789971c56261c71389771c4a385c70d8e1f1c4638547098cc31982241a709ce131229385670a89229c47388c4964e1f9c3e24ea70dce1b1295385e70b895a9c4b38944b44e319c4238bc7168e271c5226e44dd89a71352268c4c989951312262c4c1897112c638c470e8e191286251449f89331a9a24c2718c953129a253c0638e309c7338847178e2d139e27444de89bf1c6a26d44d189951c6f26044bc887112f538d64df89bd134e21f44d44e339c6624bc6fb89309c6738644994e31891620d2710c9991c02266a717ce2d1c562612716ce2d1c5e388470e8e1912aa255c4a78943128a24fc4998d4b126138be71489649c5b389c4b94e2b9c5638a471289669c57389c4ba4e2992ba37fc4af4e2792d637e44b64e259c2e38844ac4e179c36385c4a44e1b9c3e386c49c4e1f9c46387c4954e239c4638946608cbf1209389670989129c4738544904e219c2e38744a34e179c36385c49b4e1b9c3e386c4944e1f9c3e388465f8cbd1205388670989109c3f385448f4e1d9c2e386449a4e179c36385c4934e1b9c36387465e8cbb12013876709890e9c37385448e4e199c2e249470c8e1b197232dc47e4e1b9c26242a70cce151231385e70b8e19197632e447f4e199c26243270bc91b1c2b20bc48b4e1390562422708c009116e002a707c009116a002a706c0091166002a705c0091162002a704c0091152002a703c0091136002a702c00510c6001a701c00510c2001a700c00510be001a6ffc00510ba001a6fec00110b6000a6fdc00110b2000a6fcc00110ae000a6fbc00110aa000a6fac831105a213a6f9c82f105621326f8c82d1062212a6f7c82b105e21226f6c827001537ae411800a9bd320840054de79016002a6f2c8090015378e3d4800a9bc31e9c0054ddf8f4a002a6eec7a30015376e3d0800a9bb31c740054dd78e36002a6eac7190015374e38b800a9ba318cc0034dcf8c62001a6e6c62f000d372e31680069b9318ac0034dc78c52001a6e2c627000d370e31280069b83188c0034dbf8c42001a6dec5ff000536ee2fe80029b7317ec0014db78bf2000a6dac5f7000536ce2fa80029b6317c40054daf8bde002a6d6c4f7000d36ae27a80069b5313cc0034da789e2001a6d2c4ef000d368e27680069b4313ac0034d9f89d2001a6cec4e7000d366e27280069b33130c0014d978982000a6cac4bf0005364e25e80029b2311240034d8f888e001a6c6c445000d362e22180069b1311040034d87887e001a6c2c43d000d360e21d80069b0310e40034d7f87fa000a6bec3fb000535ee1fc80029af30fdc0014d7787ea000a6bac3f3000535ce1f880029ae30fb40034d6f87d6001a6b6c3e9000d35ae1f380069ad30f940034d6787c6001a6b2c3e1000d358e1ef80069ac30f740034d5f87b6001a6aec3bf0005356e1de80029ab30eec0014d578772000a6aac3b70005354e1da80029aa30ecc0014d4f8762000a6a6c3af0005352e1d680029a93001c1d580049a8f001c1d480049a8b001c1d380049a87001c1d280049a83001c1d180049a7f001c1d080049a7b000c1cf80009a77000c1ce80009a73000c1cd80009a6f000c1cc80009a6b000c1cb80009a67000c1ca80009a6300241c9800a9a5f00241c8800a9a5b00241c7800a9a570e2c0044d2987120022693c385001134961bf80089a470d0c0044d218682002268fc2a1001134760f880049a3707bc0024d1983da001268bc1d3000134560e880009a27073c0004d11839a0022687c1cb001134360e480089a17046c0024d0982320012683c1170009341608a80049a07044c0024d0181f6000267fc0f9000133f607b800099f701c40024cf980de001267bc06d000933d602c800099e7015c0004cf180aa0002677c053000133b6028800099d7013c0004ce9809a0002673c04b00013396024800499c7011c0024ce1808a001266fc025000133760028023000d336e0028021000d3366002801f000d335e002801d000d3356002801b000d334e0028019000d334600080170005333e00080150005333600080130005332e000801100053326000800f0005331e000800d0005) (ReplayFast.packedGroup 6 0x397c4d88e631c6e271a730ce631c6e39844e589e31c7227f2719d007148540565238a549c53401c5204e6b9cd638a471389e3202a39844e64e2993f2389c4ee89d313aa27dc4f5888713d1389e80a89c9138e38d480bce5d1359405672e8e5f1365397672e9015202e389c71490131c65405e709897ea02b3ffc4c75013929a0f644a75011960a381c583500f967e38145a0500da01a20d45fd829917f940365fd871317f9402e41b8c5b0642317278ccf19190e3f146424f1990823c646438fcf19093c6678c88469cb332947078ca6a01332b47088cae9cc3397c4db8e611ffe38bc4c94e5f9cbe40247098e58a0133ffc4c84e1392f220e44bd8e131dbe20ca803ca37106e28e40968844a00b2cc430f8b32a00705fc41d50019076137c2ee85889fff2624771898a9ffb27a44f584b7096237d27fdcb7b171e2e445c08b8316ea228c5b64ff99076137c2ee8ee69fef37d47face011be53fce7e787ad06c13fc66fe8ff09fd719547f54ff183b207527f7c57710713fb662082f718853fae32d8df49fd3386c771858102fd3f9e41a8fc31fcb112c2268df09fc731041778c429ae314846ce8d711be93f86420874f11c61d427efc68b107d3f762b788389fb705944284d9d8a3a36742904fd9844e08846f94fd78bd2136428e4fd58066089c0fb4fd3830e20ea7e8c84506560c2a7e7c36f1f8a21027e6c35d108d3f2e41a84690bc212327e4c83702520c640a34fc79b36368c28f4fc58fda20e27e1c83509223e9c7dfc49d1be93476049829304cd38660fe8e1910820b541678d1d1f7d3f063eb871f0fa13efe6858df29f7b17242e68833106e00d40594fbb8c3a1ab27dcc845063204941814fb788fe20ca7dac035106d3ece41e8167026e06ec0ce4fb180f620d27d7c07f010637ba7d6c2bf057a37ba7d5c311062e21427d4c83f0d22238c3494fa7906a12446c1848c9f4b3a1c0fb4fa38d1a20fa7d0c36d054a0d8a7cfc74b10813e763568ef10d453e6e25984b510a53e663ba87710ede1dcc6fa84ad095e214a7cbcc410eee310a7cac6c10d8a37d27c9c52f10a53e460808ef49f1f2104175810105a13e3618188449f172104175810105a53e2641e81c1023a068274dce9b06053e1e41d8357069e05fa7c2cabb032a2af27c1c4b90976214a772c6871dc93d9e421883b1ece137c3fe8ec50ec13cae795876a9f031e043bd88529eff136c6f84f19990a321c78c87dd107d3df635e86bb1be93dee3fd8d870d593cb63848f2c9ef329bc5424f61908613747b04f778ff619fc30d8f758d5a231c3534f7381aa20d27b8c84505620cac7ac4f6f8d2a20fa7b6c84505623dae1968f589ed31ab446486aa9ecf20ec2f484270aa63c327b2c19f10793d8e17c88509ec3210c3fe8ec51ebf1d9447387689ebb20d40e080d69e5b17b47964f5b908a0c0445583049c870cd47214f59860221127abcc6f1c1631c27aac81710513d4e44a819e9de3361c7784f51907a06e47804f4f8c361d827a6cc4118861e143c38df49e3f18743fd8f1e9e9720d40e280d69e93035c41a4f478e063b327a2c83510e603427a1c7cb11c21f427a0c267114a098a771cee3085e20d279fcba5177138266038e0918113cc66488f309e7b0ac41ac4f3b914e0d7a79cc58b10753cde152835a9e6b210c30c8db51b253cce41e845d103616f2789cf1319353cc67898c989e5f1dc43b788529e5b20544144f2b8fee1fc44294d938ece210a6decdbd1b253ca624988b909293c9e3fe84d70ec13c9640b87f70bce20a2791c8430ec623ec3b34f158ff63c52786cf0d10753c8622583fe9e3f3bfc3514f1d8a861312785c8031e153c6e62082ed18853c666428371190d3c5e32888bd0c9d3c5630e86a29e2732547068c969e0f3c1c41a4f11906a0f5c7824f0f8aae15546f84f0d8ffa3c2e26f85829dff1a0477f4f098b7623842e04f07891a232c2474f05906a1784227848c9df73bec4194f0388ae11e26becd7d1be13c0641e816b1dd13bfe33f8df09dfb36346d28df49df711e446584769df3363c6fa4d939b2637c277bc6170c8d3bd616888a105a53bce35588f30d493bc66e88df49ddf2aec0c68abc9ddb068441e4eb19d6220fa775c8431d8a391a774c19d10793b9e41d85510ffa160a772c6851be13b8e035843110753b8615282ab1c8e211a76fc063082a20fa76ec841059e0b5468582e91be53b6e196832f0a393b663518dc30d513b5e41d87ff0b053b56423854b1da71f6c3e44ed189b61472767c61b0d453b3635588e90d513b2e3fd86690d453b263ed87df04a13b1e42387cf11ea1f2a762c72d0e5e37c2761c22f04561a8c3fd88469d8311f44194ebf85623af61bb83589d771bf438088529d730de4403883a9d5f1acc7574eb78dde1bac4294eb584fe0994759c235046e37ba758ce950d223abe35b8df49d5b12044194eab90760ddc754c06902fd3a9e26d872f09893a9629388d50a413a7e1588843054a0b0442087eb1d3d3a8e06d80dd1be53a863f787db06bd3a7e30487730e993a76333866b1be13a6e155872b10813a6603487ff10753a5e14c86b30d593a5641f868d1b921a42749c8331d1a0a1c6f781d703e93a467228e8f845a08a46f74e8d90660a1c745c05f01613a2611982311bdd3a1e10b821d1be53a1665a8cc49c7738ec58f4e839c76)) (q (ReplayFast.packedGroup 6 0x399a737cb2d1cdd39c65958e70a01f2c9c73c503b9cfa40ec8078b25200a2cd2807d00f168540ee5a68b4e9c772bd471d4e8395e63a0a740caf11d0140465768e7e9cfb44dc73e901115d640ec57d5011a0222c2289bcad5226b2afc899caa922632a4c897ca83225b29b4732ca591cdb401c5244e7593de3ffa803d00b200e39d47368a1113da3992803d0071475402e4eb8e599356270272dc93f1cb5402649e8e5a9d0b3a148048e59195540268048cb29d0b3a148058e591951402e8048cb09eaf3d5c636900b18c53d5e7ab8c76a027404c635900b18c1404e7ab8c749cab3954634900b18bd39567ab8c729c3b38748068c049c3b38246084e579cae40346014e579c12303a709ce13201a2ffa709ce091815399e7338e13200a2cf2709d00f1695399e5a68b569cdf39bc73390051675399e8078b489cdf2d345aa4e719ce239bc8028b389cdf403c5a34e71969a2d4a73cce791ce2401459b4e71a01e2d1273ccb4d16a138ee71d8e7920762c0a73cd01116213a0e7418e7920762c0273cd011161d3a067408e7920762bfa73cd011161939fe73f8e7920762bf273cd011161539de73b8e791cd228547384e77a00e28fa7ffcfff1cee39bc7338a129fff401c51e4e5b9cb63ffc7098e571c3a3954809512b899a20e2894c2b710860aac3928840a24f31948168c66a24b1ca4264854b2149448e5f8828117dd3e4e35a86b11f263aba6d8c8350bb612446d8851ea24337ec097810d01f9447e6fe86370c321802817c83d0bc240ba814c7d910821f7c3ed902905a93e666fc807500d2016a7c8c84105d63e427e0cfc1108d3e6e3b787711f363e627aac6ff0e1e1c347d8826a9c2338447aa4f2d9c223cb288ecdf91e413b861518ee09e4b3844792511b908e1f6439387c89d4f37ec7534ebf9d7e211a88cc52d02be27ac4f484a5094640fc0778832a22f0c044224e3f88de151471f5115906611ec4608eaca22720e42bc88c30aed3d167a28f729deb3bd44204f099e1220f2888ce0100e5443e1ac8846a21b0d84423510b8b1220ea884c5751071441e2b98838a20b161c41d51038b0a20ea880ce070be543fe128883ea1fb37f43004e0b9c161eaa87dc74d108143e63b18842a1ef1dac42150f58eca210a706ce0d101943ce7028634a1e31d8442150ef8ed2210a876ce0f070d43ae05a8832a1d311e441950e788ee20ca872c47b1065438e2de883ca1c316e441e50df8d2620fa86ec68f107d394e7718e52a1b737f40ea50d98d2220fa86bcdff07dd43561678840a1a737ec07e50d184a620fa867c255107d433612b883ea197380c27c50c99bf2016a863c0af1065431605c8832a18702c441950c1816620ca85fc0b7106542f66fb8026a1770b5442050b985a2210285bc2d3108142d60a58836a167051c41b50b1828620da857c149106d42b61848844a1570c0c42250a9860e2112853c305108942966fd84c4a147060c41d50a1830a20ea84fc181107542761858844a1371d3c42050998ea2210284bc753108142567078824a1271f2c42350918f9e211a847ce11105142363e38846a11716fc41e50898ae220e2843c749108142163e88846a1071f3442350818f92211a83fc0cf106941f61ad8846a0f7068c41e5079834a20f283bc1a1107941d62498834a0e737e41ff5071892e20d2837c48d106941b624a8834a0d7123c41a50678b8220f2834c4911069405e2dd883c9c5716dc41e504d9c220e32734ce69209a27cc4fa89eb13d238dc715904d13e638dc4f489eb13ea128c41a89d513b2270c80b89a71c4a26a2715c83301c6274c4ec89c3202e389e4d38089135141368268e2713aa274c7158e2713a641a48269067202e27144d58e5b1ffe384c72b8e1d2026395449e8869127d41a671389d3209a20cc4df89c320ce405a715c9bd138638ac80b5067934e01f44d450658376069a7becbcd1efa2f3a831c83d0b7223642de5061828a20da82fc091011a37ba82ec8330b9210447604ecb8c3a3b2a82dc835038a00fc0675059855237ba82bc0d31069415635f86c310a5414e6718df2a0a30c244225013a0262542713ce2713b93c6678c8c8aa09f3c64644504d9c4e277a709ce1312f93ffe7ff898c99cb00cc67281f6a09720e420790499072164c2ba50479702087c5c150459576165c55e5043979a1ae45e7504183ea346c0fb503f8a6a058c6fa903d9c0a37ca81dcaf920362bda81ccac915962aec55e8aaf11322a9a81bc583107540d6131887b04d940ce41980b110ee02ba818c5e10b6d40be23485b6a05b1e6c1978842a05707f443381f8a053077c41f5027908a0ad4812c32d0601408e35a86b110a54086334866d1d7b3af44234ed7907610b476b501f866a0484186501d903a0f1a80dc5e5107a06fc0e1883b0bd620d280cc83d03563d92731c83d0356067c718c17502e637ba71ac293052a20d4710c42d091938be26f851c9c5b096435c883e9c7321041528313059d397e17288429cc337dc1e04e23860a211270fc8390af2234c2ba4e17899215c2719c6730cde37c280ad0151c66385c70f8e6b1432388c7308e5f1c7238b47178e2113f627a44fe89a71c6a38c44d489a713d627a44bc897b013a11cc4194e319302265471889a9134e27ac4f48989131602f424288349c63268c4c889a1136e272c71889e09cbf) (ReplayFast.packedGroup 6 0x48f46248c4b1e3630c461b4fff844e07ca71bcabb0b322af2735ce6b1c6e3ffa6f0cde110a54a5680480371cb54a4e5b08b74a52331043c78c42a51f29a40ae8a6aa51b3abc7ba528b8d6e108c3545289984a30da6b1ce2f09be358a943ca690a6a29aa942ca9115314a0e41d84d30a4a36a479c52819076134c8858da90a4949fe6c28df49b13362479c4f739d463dca93ecabb0b362af27cacbcd1f2a2f3a6c4cd871b0243626c8cd911b124362882d1051b3e40da6c5cf6f1b163e8a93dc16702d237ba888c067222149e639c9088a4ef192c472864ca4eb20f40d5811d1dd949ce534852d14d549c64218c331e3645ac61c8c49247949be3fd837d108549b63568d870d4549ae55d85a3157949a675190c09daf1ffc2168ed71b3e44126b1cd630a4949762c7925ca4cf0f5c41a51f3907616448f952659dbe1044861526393d627a407780f11be549868528df0a4bf369c7f7525d8b2a214a92dcbc517ad496602e90c8a4af0a4c41a5255964247f45915253907a0704928c1311dd1493e195909ca49b010c8da524b8c221ab46e68650a48b491475786a8a49306ec78052478c221942922c8c9084a489a921c27b04c94906614923f98723122716ce2d1be548f68b990131e2644fc73d8f311cd148ee1089034a473164c6fa5237837620d291aca99155d48ce8dc8844a4631024839522f908a0cb49074ef9906a10b43548ed91df241d2916c593220948ae2078696a453164c2129104a44b20d43869224a44f3abc6fa86110d59489641a842d07ae41ba911c40520e548867cf8da7212d487e41e8ee9111a41ea90ec83b09a61644885521b9b5a36848855219a0e2231c8345217908a04a490ac845062a3e32909c8350936108c83a5211885241ca907c84502623d62906c83f1bea3abc20790dea41720ec26f842d100640da7e2c7ef1f8a20fa904cd6f1ad64392903d0891b123fba902c6610cba214a901c319106d471e8e3883aa40302040428deea3ff40b485351fd9c92078441f51fb8dda1bd479751f9a05a0cd432351f78c0e447a8fac319006a07d2851d0a3111642828f9c4d7221547c60ac8ff6a3df40b485351bf86da46fa85ac8372166222485a4f6b82423daa8f6d02d0656191a8f5d12923c147a607a80f310a1479e27f81291c5547963cc8e2ea3c713f427d8df0a3c313fc85551df824a37ba8eec6030c1a43f28edc5d90bce3cba8eccfa720d235bc8e24f5f9ebe210a8ebc6470c9637046b851d583ee227c0fd51d39066103424d8ec0a3a3132c6fa51cf8996441a8e6c7210e4637c28e5c121106d472618991b8a38f10842c98f3911ae44128ddc721237547163b987751be9470e89482a3056221043ec9080a383385441951bf9f8a42028dec085234546ee302911ea37342ac448909ca0b30a9c82c51b783ae436a8dac029010a047c85e51b38b9a172441980811d1946c688791af82e205bc6f751ad805a469a8d5c1ab0366438a8d4c15902b637ca8d3c1df063a07d27e2cfc506e221028d2c71f1d360c4c42051a3805604d485e51a188c241ca8cfc7270e5237c28cec53f1071466e39391998c2e43f28cbc6f3051220fa8cac6f30de220cc18c803503ed464e6db8dbb21e1464641e84fd08e238aa8c7c313108a0a8c7e850c59066431443790c0a31b308c61a4e13982e2fcc709518b97a22f828c4d13b1785461e5d68bc2a30b2eb45df5183970e2e728c0cb5d16e1403e5ae8b76a0234044807512f95822b5a89bcac115b939fe8968aaa9cfb2a545554e79952a2ac2732ce65150944d65258a60a00f401c52d513d9496296a89dd13b227a2eba89dd13922762e7a89cd00522722e22802d03b200a2dca81dd03b226a39e473e8b28a07740ec5af5135a26a39fc89b8aeea26b44cc89a8ad8a26744c48998ac2a26344b48988aaca25b44b48978a96a25b39948968a869ccb39b47328a709cdb401c7368a5c9a9b37e46668e891a99401e73a9007149945fe0908836a2fb37dc0208026a2f71c3c14d4ff7844e196433182211fed40fe296815f207d45e641e84fd0bc211942db4f1d89f61c8c6fd84db09923c72790c681080a37e42a684291e413d8669c8d351ec145de40f8436a2eb207420c4f19853e0a7272cc3830679402e1c081e69cbb0e040834e6b9cd639727ffce6b13b23ffc80589f09ceb39ac73a8e5913b53d5e7ab8f18a01b403478c51419eae45028b9d00d228145c661f8c4ea2df30f4627516d987e31328b5cc3d189945a660e8c2ea2cf3074616516597d638728b1cbc917b945865e58bdaa2bf2f245ed515d974a2eea8adcba7177145665be8b92a2af2dfc5c9515596fe2e528a9ce6716d138ee5718e3aa2a32b9471d514f95722b328a6cab71599452e55c8acea2932a345505015a02a29f28a3d01514f539764ec8e749cd739ac72e89ae9cd726ac4e24e85993e3a12734cc9d1d0939ce64f8ca29cf732746515145a28a2992714d14514c540568a2901514cd39de73b8a4ea28b45147148e7b1ce639a47358a16a28b39dc52951439cee2942742cca11d093c4e6498f129e33320c78c514199023c62827cc7f209d44fe63e904e9eaf31647ab500d98ae3d5a809cc55202539566298e549c3b2fe470e4e5797ee395a704cbf51c1240346004e099c12303289ecb9b22772e1489ccb6f200b40ec5ad4e67965e))) (q (q (ReplayFast.packedGroup 6 0x20cc97d8834a76b1f9484a53b39e363d3442153b1970208945c153af9706088c5c052e19702228c5c1518ba3164b829d6c845063213fc85453ab8e0e0f5c32552478dfe491a9d4c8350e0e41ba9d3c6f10dd14e9641e8e2b119a422a9d1c0e3096220ca7e2cfc510714e8622b84050a7a4e529cfc123024e37ba85fd0bf10654e7674e9230a737236c7ee539990762a948228eef955e2b12998c833137e4cc2920d32724814af695e883e9f0b3e147778850a2233a8c8884ef989aa1e6428f88d90a45441641d92c7220a3be2785cf0b10754e5e33c867d1be14e5633e842b20e54e4e11881d7256149f609c8cc7005649f29c8c02b03e94e3e05280a720823a8a81ccacb20722a94557538da0f221e47744f299e5220d27e0c7fb1f814e2e04790bca713075c0ff527d9bde3ebc85e4e379c6e49f46fa4f6385e221427f6cc4118863fb47b1538795764c4c55e5385906e06ac859538383f222740fb53539d8a4d4a670cce119c6431a9a6d34d106d4e0603a80771bdd33968208ce51be54dfe9938c28a19f2274867537d881a37d29bdc2f30eee210a9bcc47108de37c29bbcee30d45421e420912b210d4dd637f86a2a6e740b419588430ff643da9b8c4070c0a37c281bc5df206d43d642190f711aa43d29b7ce8703f147062e4841121d13b7e76f91c0a6cf20dc18c9366a6af4d5c41e536d8a8e1f6c3e9536b8aa21ff43e953698a8e20e29b3c03520c14d963ed9088a6c7367c29153619082077c70c535f8c3643f29aec7d90fa54d6e14391f4a6b31e647234fbb8dfe3eea9abc5dd23214d5638f93538ff61f4a9a8c837269a42ba9a7c5cd21654d36081912b10814d2e2388ee49afb356c6dc8d7ca6932db45c68b5923014d1e13d822f04c948462319210a4df211c937867b21054b96972816d107533de8618cf721814d1641e808725414d0e5348a6b02be058c6f94fbf89363efa764c7d91d92077c420534183be0c4c0fa533fa0c2341c859533d906a41a4462906ca677076c0fe533987ae41a299bc0df01c2214279bc84706da3cda99ac83308a63b02999c02d024e4182998ce6b1cea4b444e9532f9d1e490a81dce031be9384e03d8093106638948334e658336419c22f807d106548f641f87db257d4a5e41f92bb21b9449e41e845d1036418a977d2ef224e4a5a977c841224e30ec8b892ef24794a5622790669cb7396c52b8833252a26fc5238e64a4e3449c9385165a24e48f2806d1272019448e8919164a5c34b848918e129cab449c72a4e09a24638228a1ce5b2285404692a9010a013396c92a900920762dda738d2551ce144ce72d900922662b72737d2551cdd454e92a91529cef396c73b51459cb6451289dd00924aa396c89d8bbea00b396c92a9009200939fe72d90091cfd44c672d9009226144e68048e5b24aa44e45ce5007a012396c803532da012396c8998ad6a657396c8048e649cdb396c8048e6c9ceb396c8048e749cd7396c8048e6aa25b396c804912d156145268a39148a313396c92a9009231145ce89391729eaf449c7ab5141a24e4502809d127202545a69709168a2cf4b848b34e57a246395a70ed12317da3872994d2e118314c9e9708c1aa64b115422c8df0a6470dec1948297038e4132818d03110794c8641e884506263d9485580970132416298fc2a310854c7641b812910894c6e09b81391bdd4c662a3883d0a7e20ec0dc9078a62f40e45478a98a62b20d46a183cb1f854c4e2d285a31be94c4641c85390b26387a987c8431bea47143098d92a61b20dc0d5812920c143ae3cd8f58a17f42fc43290eaa61719d433b8df0a6131ff494dc7d725354c1e5c08ff717054c164228335026a3d6295ec6f125794c0e1eb87990c8d3b7e76f8838a603211c2a887ff21194bfe21286a6a5fb20ec3fe84df22154bee4f584a313d1389e4d389a91c4e114c41952f9a38a1c7c7af52f78e3e471484c52f59bea183c7ce52f3a33e4b746f852f1907a04c40dc9078a5df31246258f97186630da976cf6f25d718246fa52e9863204a4973d0ab115e429a70ac21904362142724ce49049e38547d15103a206236c81b52e58a8220e280ac77705ea210a96ec8410fae18147cf4e298e1e1bfc7a051479cb6451c7148a5725c64b7480a4e299c524052971d28f14894b864228c132252305272dca0d1cb628345078103106d396e420912b141d449e8938844a01320dc80480391cb54b7e9578832a5bb39dc8a252db88c6109c8395275907a01e40e09274a5b304a496bc32b06194b563e187b721e14b4e3c7878d1be94b464f580e313d14a9695290eea59f09ec13752cd88c6119c6f85229a45220ea965c041259300a485e52c7a0ea358483752c5906612746b58fb6a58722fc872522d9076108491652c1893e128442952bf907e392495ec4111f454aee4608f6ea39f37346e390dc9fdf3fbc45f91cea57320d46fa83cd1f854ade41a849b084241d295ac32d06194476213911ca39f20e42c891ce9fdf20e42c884cb1fdd4ace30e876c9b4b42246d29108a56307ac86d52af85121bec41f52ad805a42f2955cd6f1ad6439a954c835085a3c1a953cd9f0a3d4a966e290f0a5470d941b152a1907a06ac0948eeca53f2114094929d862a42aa94dc71f2125494641e81b924a1492e351924b0d5a361c6fa5299885a1a8a94bcc3b22e2) (ReplayFast.packedGroup 6 0x531e09494c58632429a9b8c83f252e4dc47d454c39b2623a487754c1825e04d475954bf82560494759520b907617a490554a19f6e3b0401c940f20c15086139942099c7338ca5054bd907a172483154bb907a151c83154b997023f645c154b7971e3fec5c08b83291a2d8432c9387296b3a045628adaa9672e0481d8b82a10b4214846542d841607e2a58c6f129614126824942ca19b03fc86a4cf987b2010432650ffa1fe33e486654b188221a5aa57c83f082252b2740d1451d0140468a290109d0745147415151a28a454271dd1451c7540168a29004a273451489c526990664cfc93454ad907e1f6c7d1508591be4212a55cc311086495461c92ef22e230948b28c211f2e3122a54c83d03723ba2a53c091007e42f2a52c087012620cca0a9224a9471c1c8eb50ed86d643b2a50c833005e4312892c4d92249527e41e84fb205d527642282a3062a42a2920c8470fb619a4849515b96c22dec7fd91551746456c5da915f178a4f3c5eb916b27d249048b24ed3908e19c4769549b908e206c33d908ca61b20dc01a930ca50b2b2481c904525094dee9bd90151be544a68948844a9333ae41bb90f8a6274c4c41c549789aa14a42925495908a0c6409490aaa92720f4978887924a14a0e41d928311924a02a48c6110d663da2935d26b1071523e1eb85e11b3952365c086631705522e5638a8f1cf9522660f8c24a90f2114a3291e0a44b48942f48834a90b18e41ea8646a907210c87888f721f152061e786630c9151fe61882db186551f66688ccb1d6551ee2f484df0b1951e63eb9354a8ef2114927888f1ee151d69a690d4a44f4a2c91354738c8235c2a38d19723e94df69be883e9a1720ec0dd90a11a0a400a71cc8411c720c4c68590baa8df4c747c6546d8822439aa35c42920dd51a6a07901b20f14df69be8eb0a84b20fc3599424a8cf211418c81291f19519618c8836a6d7206c9b554638b8a175c84554618a9615346f85237a46e487aa2fc8470d064232a2ecfc506da4242a2dc4ad09663d328a2cae9281e2b9a8b4d169228a516452f5145a28a29daa2cca6914d6224c52b54579072151c3ed8411269a172484454558456490a98ed31d23c220f2a29c41121d220dc2e481291079514625284ab1be936660438f409af735ec6cc8df0a89f20f42ee84ff1c553a2e4198def24023a2a79ec5390a8e152441d884706ee08ac79e544d862607640fa544b8c3e07ac32354498f26197c324524f8562493a965c12b2595511e4198287006a40caa22c5491071510e23084651be151062039072a87f1a8c47686a4a87b1c3c37f826ca8771c3c3868263012620d2a1cc131034d50de5eb93e926fd4a3e5239135106e29cc53a928f286b295c89e5433907a021c0d58f52a863406c0dd92670a413d4e41e8f531dd950be14090d8a493492441e504ba09650b66d28df4a85738cc87e541d87ae5072a14c6831c89509e01c8e60a84b182494b54239d5e37d430a86aca84309f4428541f84ee09b2a0ec5e91c5d506e15982b527b94aa641a870d2551399e41e8f6510fe41e28a5c5df1c5538363f08e0ca29f453c8a58abb157a2acc5538899154939c642087d91f3d47c66b78d6520d946e642291b91fa2427481691d6a25720dc89584cb23e242ba8edc83523b64762993c8411e5e214c3f090faa247448c9934e1d9c3a4c9a8b3ce1d22cd3a067408e70a2d3451453c5327a64e45a292ad327185538267048bd117c939be73792551cce2daaa0cce6f16cd4ca67378b649c1338249944e5797d2395a9eec09727b9505e8168844a82b38942298834a827201c1be883aa82338942368834a81f20dc41c85d5036620caa06ce2508d620d29edcd4127b54e7669c939ca223336c88852f9a5f2210a97bd2f710814bce9798840a42319942049210a4df0ddc937540b863220da94ac83d0bc24a5298acd4126294b2e03b92caa63f21143cf8799263e4272974d2e9108950260d58836a6134c244234fef9fde20e276bced71075501e22785d9093e41a28fbc72123ed501618988449ed73dac422519b8cfe466a8d0c545081246828e4d1c91089500e816830a9a9b331c6a653cb807e4f2a9c9c2b927253d8e33e9210a07719647ec866320753f8e6208c431fc63d8a9c6d38d1079473e29e8403083a41ca95dcdc7107e373495d91cea803151420d8403234146ee33791baa31f463c4224fcf9f9e1ec47e64e519dbe3942726d1fd1c9944d68a19134a0af20d40339056a72b14f49ca53ffa03606ec881d10310754ff60dd883aa7f71fec84253f98fb6420a9fbc7ff21054fd62a39080a7e7211c7d6907ca7e33eb486d529b908e19a43fd929aa7df1fec76353ed908a4fae18990aaa5630acc95853e997ce395a9f3c3d70a394f6e9ed8840a7cb010c85e53e3863e43b29f0c5dd23ad4f7e33487ff0d514f7604c8deea7b7471426590faa7b3132485250958fd242529ebd01b243d4f5615682af1bdd4e6e41c939b21114e562049394a7a70a4c13753d18116023c6f74e258112389441953cfa246459a9e6cb5916c14f2e03b811f25914f267cb8842a78f39b49958f79251e295a9e2c3191c2a4e0a9dcd3b9208620fa9e1c83520ae21b47a453c197a64efe9948be31c114ef63c48c42a147428c41d53bb865a210a9dccbcd04b62f3a9dbccdb19b227ac4f4926301ca)) (q (ReplayFast.packedGroup 6 0x50fa8adc0a323e944fe89f8f309ca318743244e1586623852a81c36506d2214275dcebb2a05508ea118e5122b552ae72894aaa5df394492a92ef24e25222713cebb1c4e4f1aab1ce5125dd396e7138ebb1cb540267289270a2cb39448b25183a846460a8a2cebb1c4e451480451339c4e3aec899515da846457279fd4231e7d44eea118e271d76451489d4e7f9c4e3aec73f51319c4e3aec89850079c4e401a996ce271d764cb2995ce271d764caa736ce271cd939ae7138e6a9ef33aec7bc512d9d76389c89651499d7645228a3cebb228e2a345515189a8463aec713914523113c4e7288f129e6339447985561a8462e82aafcebb1515557675d8a88aab7508c5d15509aa1207f2aacc4110b9254d46b390e8aa6b172482e953522294aae9558648aaaf1c341e98646a227387c8895555a5563abc6fa8dc721bd554e30e90f6aaa3211c886889720f9553e402943eaa9b20d41498262aa9736947585549907210443f594251afd3d161048f44aa8f3a546bf554584ca22041365509a55e5422aa1ce951df936b642184d51b5a530aaa0c84309aa1dd4a61553fa5ca05ac831553d831a427aa9dc3cf289148e62c89238aa7300b48be5537882217242278fbf1d5a4174a9ad5112a674abc0fa5475805a02448be5113a212444c7e29474aa6300b4a534da79086367c7ee8da71b36530aa97d34d211154b642184d51b3e364c6d38fdcaa57417c1315529906a113c38692132571549e2e486f108ba3bf26cfcd9f1b5a364a89cc27f23e9401675d94231c4e40148c18d9722714b4e9bd8e0125a539c62648e70aa4b39f489bd1371d01548e41a870726715326213942aa82f211c33893f89b2f4b845b64e519ca2210c6468805191d39466469413191d508e5cb9423172e19b45cc5423907e08bc5cc54ef956a40e28dfc36d108e3f148df88fb2105495ea06844f24ae3d0292fcdad24bd53d62cb819310753bf62b5905d21d2359c77e4d7fa1123bf4884551f907e199437890d89d7729fc9728a80a2eb211418c9232a62f20ec5538ab3262d51be894946ea88b021c13f82649e6f211c1158f36aa43351c4218d430c2a43d48e288412a4251148ba88471d76547c6e094f9108a0a94189909d205a35fca8f944522ea211c4228d471086350c30a90f5238a210418982a5213a3aeca7c94f5047220e410894dc9aff0f54324870f0e1a20d46bf8239252e3dbc419828129dd35fea6e8838a9eb53e4a2292971ede53d4419828129e220d2a6ec83f206a09b4419828129b954868ba88472a3e5484a228ebb107e53e44218d471a8635246bf8239252e3dbca11883305021c3c04382669aff351c4218d430c2a43d48e2884122ea211ca8f94451d7635fca7c8e511be2365c952941729915486421944522ea211c75d883f2a3e53e46a38d431a92548411c92971ede53d4a118833050220d4387807b04cd5486421861521ea20f4a228ebb2a3e53e472894d31071394641f8d471a863524333929725ea20cc3879034a9ab211ca6a910ea2eb3aec41f86692a3e5114a7c8ebb1ede4a5c4198283107e210c6a38d431a9253d4a1188350e1e53ba75dc8451086185487a8ebb2a0a211a75dcebb108618546a38d4321ea47148ba8547107145d641e80991082025c82c9495106d45de10181fc9d77547c421861529f23aec34186ad0e1e3d0275dd51f1c89394e82f8834aa1700cc10e9382aa3b00cc7d24d7fa9f235fc421551fa9f2210c6bf94f9288a210c6a38d431a92547ca8e950b107e19947b786c7284553ae36e86cd1edd53369bf8c38a85718dc31c8df0aa172114a8588471086541430a90f4aa3f210c6cb879925495476a22951d107e547c6e2942b2a16211c6a388431a86547c8e28841288a1de46e2877f29f25474a68883f299a4b946a48665252e3dbc37794eb2846394c2bf86c90d963aec21a917722ea156c72885590abe13f42eb9017299620daa15d42b1be1547e421861521e95476422950b108e210ca82861521e954166a38d43238a1e1442083132a09546ea8881f4aa333adc7b75391850e4e42a85d50b1071545e4208773212d477e09591de9aff18546bf5515a302544e89790109ca71a9c2bf8e52aa2300e441b550b8a8e19eca6692e52a15543e6a890e8aa1b20f40dd93d1243d542e4228843107a351c6a194f50c2a20d487a81bb238a2104a8582a705524f4490f8836aa17519c41b5509807243a2a83c1df03f937066e08dcf21e954161b681df054a42eaa81ce27106e4d0c9db93c6aa032aec0c78abca9ff064c5478abd15323bbaa7ec83d0376024c90f54fb837604a40d58079034d53e66e18dd121e953de97288e1292553d6421861521ea37447ba54f3a38a2102a78c29329df01ec13354ed852601ec13554eb8d4e23c435254e9908a0a948e454e79be24e5c87e4e539eea394c35354e58472098a998ce27106a274c97d8e6c9ceb389c73a93309c4f269c4d48e271c4a20d2a71ca9b155e522aa22cdbf1b9643d2972d2e5288a20f2a70c3d70e1a194aa6fd32916f153762088fdea9b70db41528f37112e4432a6cc5e30f2e423a6bfcd7f1aee1a9aa6bcad30b622b42a6ac8ad1f99534e2a185451be1534641f8fdf11de4372a67d4c7108939d673a8e6b25f62752a66c8431076137c3cc92a4a99721141529216a993211418982a52139) (ReplayFast.packedGroup 6 0x38ba946c75b2519508e41d854f0856177478554e3954e4c5ca718adf15b63a0ca1154978bae525ab43c3cb20d15a161019034ac3f27ac4f4961f24c55a0e115827b04c955b6ab68c429c7b00f40738e3ca06f20ec2169036ad03210c3ba84d1298559fea0781ab21c159f66d28eae9c2f385c41c4fff80663ffa9dac6f9276959ee42194c321ee20147f4566b98f659aab3ccd4b0c8d4cb69969010acef09fca785531823e54c2a84d509106559d62e785c71e5d425637c9094ace7087c8b2567195a2575a881c83b10061774881508f9002423ab31c28104ee598a918c41f24615596ab29636acdf177429c8e2aaa1354240fc542d9066082ca84942cac5b58b4a71566d850207d40168eb32b3159ae5e38bd727d23874a559669a77e2f4cb33cbbd1781598e41991c120ba359cb3156379d5e4714b1b8df4accb3c3ca3c56638fd65622b30c8332a823a04a9b5315906a350c98a565f84563912740c7eb284944ce8998e80a3834704419565d86da3a24aa8565ba5ca424ab2cd1c521ed595e115827722ed59566aa8df0a0e320d47df90711f85590e423836d2aa2590c86a56538d6e437ab28cf791cf1593e73e964dabb23de2b25c61d2c931bfca4255c99a8a5722b23c7eb29615916547932cac8703fc7444f47906a1c0c7a38f290d663efab20c70f04c558fe115941e9f273e4c752563d87a21472b1cd639107958ee24f8fbf094213547c094c2ac7305aca7e56378c2a182487956359076200c21685e92207137c881528fa51e5572b19d00f2bcd55865c69560ac63113c818562f8dee4172afecb612bf958b6b108ac4ac570a0413b94aeac533efc7f28fb6a9ff3de470294ff2685589e4f580e713d144667bc911914d554e60479538ac4b1fac844514ba886452aae9c9e901d2574ab11cfc506da551ab10d045154d44665239119106d3fd66208c431e9a0bf417d8ff4ac3f3814a28538d907a4e3483b80831c61371642186131b8a43daab5c6132ad637346e38696ab1f2aec55e818f2b1d58764de8833148e20dc41a89d325f6389ab0dc8430ee6184c87b4fe1840245928e8d1d11fc158666a48d431a8e4c3aaffcaa7158a522caff9386a25f4044897961795762af49c38193031e40f2b0acabb157a064c0c78e86ac2733a48615611a4aa30e2b07c1f52a2243a2b06c1a9034d582e32c82212c134044aec8f31225d3aeeaec9130a7b314ec9ec55ed937a291caf68f791c0a3aeab03d3d51fe158169399306ac072e045c1948d2ac9580630c9302abff4a1c7bc533d879a4cf29a4c77b2581412641c853d08ae4124ad0d5a121d14b86ab092e12691406641e8087203157f65ba95e6abf750340438e2aabf3054c52b4dc59b9e3712afbce031be544667bc8e27223229a2afacadf1d0557ce29c85c921c557c63048696abdf29ccaae55ed937a20cc52388371ef2389c9398ffcabd702649e355e9a07e29aa96dc40925b5579e5c59560abcb00d49c24e419c824712670cce11be5508e9948e8128454b6e29e92daabc73de454d53e78bc24f9a798cf791cf9413e8278f30aa2b54548c155e1a30252cc8c155df96c62dd2aeecb8b2ac22ec2aedd1c51b2557665348a6b26863804ac05333a66620daaebcadb1d0157567bc8a9b155d574e0758850aba3097c0fa516583fa21ac0fd523fa2d64dfc91f9164a5a731049698c42ab9f196492353d989ba4f628d1c03f00ee468aae6c7e90fc6214a78ccdf1234310a48d050318bc240c446e9016a2f734a469082031a3e0ce48bd8f19067d36262c98d88ab9746048c155c99a7e3abc2118f46ab8f09fc0fa53f5908e1f6c9fa55c584ce3d04a1755c3908e08aca6d54f5957653d455e55b990861854adc508f8bc6423a9fec83d25ca14fc9fe8ee8ab8319643088648ab7f06ec0498ee8ab7b2e049028b82a44f1c34913552fa17642e47e2952eab771c3cac955b98f0a43e2adbc6130cb21922adac6151ee956ce6e38fdeab6320f40499252ab5f20f4a6994bca5ff1adc97f54418a9e5102ad6c7f510a556ae957870f0e1a50f4ac9883501223acaad4c0932491569e11f82492aa1569622e8451249220d27afc8d71ebd412e41c84112aea43a46b3904aab470f3c76d55a19ace3b02acfc29104e6099aacec4111c2f1fac70b559b88221fac78e8fa30c0a4c928ebcd5323ad566695786f104c9565e718910eab2b1bc4874544188565102aa6c44f08ba5532ac9d2af0de2099a8ccc605233156469e7916aab1f53d46f954798cd251e2ac6ca471c4d562e388908e9ebf350c6a38f5ea5734adc95c551790821824a8b50fd8c0a186487e5589aa82561ea12937cab0b18147d15583879637d26e2cdc52ad5560629685351be94d8e6d49362a33718148cd557f906a1784a94557d906a5094aa0937d262b3efc98a83cb20e3231c8384f5f9086471487b8f5f0c26135c6fa557b95762b12abccfbf1d8135b66b08d6d0a414a9e3ed88389f8f3f1c7ee8da9254d55de6d48fdcaaeb4454a889533aa663b028bbd17704d955c6ab8883caae7503c88a5571835206d483c556f9ac64122873cd6121cd55b63be878310a555ae32688bb0ca150ee37f943aa23b14f488e55698a6a42caab3c6052579559632c8df4a4e318749384de19bb237829e3c02d217a08240fc54898b26164492e86571be949c6386842d1006)))) (q (q (q (ReplayFast.packedGroup 6 0xd48fa935b2056456c05580ad257a3a549b390b3267e18149a68d91115e210c17f8319205a0cd49e38f451d0e3eb42f08e011e3a37e4ac08df123c6355a6c8c63911d6534c2bd8d911b3d48c63788f0108ba20e42e48411108a5b044579129106e0c6481691c12ab254246a8863729a611749184d9f908618746cf95651fee19246b08d5f0905355e6ab8520a463210c78e9541285648c4ab253959e022114b6088af107240b49ca883a9ebf210c7af9618a72b210c9ca96a11b2a4f62780c8452d8222bc42182ff057e0af489488390fd620dc18c902d107a3c0441e88452d8222bc17f82a5057e0af489488390fd620dc8168faf10661044b15816b2a1a5694af84f01a2724f74419965f082259b47d18605261a05aca868f511ea63c0441a940f20363beca888d510c7618f480e8e4f2afa0f2c6b48fe509b6147a986c8af205a3d1e41d884309be5a82af8c83510661bc442195410e0657c480d9079281e3b042438f46abe3484c98a8eaf2be237d27d7c83d106e0c648168035205606ac7d7930d1cc64e14690938d267e392c808814d1a5558ae422902d2d8222bcb154d2b9a56042472c8338ac57210c41d84df2d415b0641b8845292a20f441c96c10a8e0c648f090ab2c5620dc422949510725b04b559139106558ae89c94bf1066172494a88352a8a4634b158e810c0a3fee419883d0a8e172494a88352a8a0a0420887eb1ff656749924ffbaa6a55646bf56ab907a151c2e49126ad8320dc422949515a22d645238e7722d2451c5478a9d229e39ccb60917514ae297c18c883d23c242ac41c87eb18a240b4b5588431e3a3fec41b884510725aacb609193292a20f48ba88431e3a0c648f090ab0fd640b420885c908ba1bc4a9d960f2a3e4af474086052d6217242088319205a35446ab9453090647d4815915b01563d142f08d9d1f7d5ac6a698df1211238fc39c873f0d361a7487b5193906609fc8fa4ffb97be44e4a5f8833137a10442e48e75227a557454c8ab5207257d49948ffb107a172442184df10065b0c8c993249ff72a9c55795ff2bae2d845bd8ffb22aa556ca3895092d62569c8c6917b04d95ac641985c9082254248218a8f1752557c8b0942d16da2dd4b588bb12cd551c6a0693252cbe5664ac24edb89aa43e2b61c83d0a72177483356abad82211441b8319292a20f48f090ab02563ee441c87eb2d560cac41b9495063220f48f0953b227220cab55d139297e20cc75f84110b92567497281712212422494a8def106a37f4aa2918d2d5554ee31b883d0c72534c47587eb08221724ace845d0de256bc6d2942b20ce20644098e3f0bae583ca8f8eb120461a6ca9d560f86324d6cad3960ead83211441b8839292a20f48ba883b0bba14e418c91e1205a4a0cb609495107a20ec29c91750bba0c648f0902d250642ac3f596c31076177429c87eb272a1364ace8edb10660f3c9ad94711d5e362497656c3a27252fc41984110b925674b5190672a8a463499282812b095b0642191031ac6137c40184251bea1854a4153958c6e4e54a1556bf805a3eb2b05cb592bce55845c08b832c164602a64c83529924ea2abdc8351086550438194c3262a484c8e255ffabfe55eab5ecd6d1be95aee0d790c4a43b3ce4464921ca8a327aca2889e8ad7314a42958852a5ff239497f56b785be0b74887559d9072150c2e4959cad6b39ac73a89d5137e5ace2e49294ad63579cb26865917055abe735913cad5b2e3caaf56aba64a0a04aa1518d8456582613b95449c6f35c4324548d80d24322b26cb6d16b2579cb528b81170639f4110964caac72db45ac95f526522de48aa8f3f22be4f3caeb8b611ff62dd4aaf8bc517ae4fa49bf9563184a4efc5e98bc11762579cab08b81170652348c08659044238dcb044f57984e30dc62590131eae39ec8c68e68abfb57f45d856a98fd6561ab53c8390a86385ab52d5e72ac252348c093872a255a8e41a83d70bd24aa27a2c2031e8946368278e55188a311c78d8c1f23195a7e78e969ea24b11bc9bc91e322495a8642188030c3a520ab4fd1bb26f15a765e38bd6ad3729a40b08a6aad330b5ca975697906a50348185395a6f24e52a45c6b70d5553fea2b90d4abff2a9c41d95ff29fe522a9becd451a7e4df2a20c455288157a6af48a68ad2b4e7c83b569394d2560453556918526457675982629cdf132c8655543907e1594aa1527d9996332493e5151a2a239ba71dce3b1cdd454e8a891529ce738ec8a94f139e2639ca73dcf131cf5556eaad915cad1f556c5db555faab62ed28b4d1692abd3a0e5708e82aabb29d4aae5643ac862102824d049106536266c4883aaaab555441f5629ac5220caabad57510653bf62b28efcacbb5974423514ba29620f2aa6d40d2a99549ea938832a8a7514c419566facde20f2b18d631107957ceaf9883ca06340c441e53fd8a8e4ff287ec72121f946663339198ab4b5044ad2525788ba495aa7dc16b29f5536ea6d8846a98f531c422524fa49e21129edcd4527b54e76699939ca86306e4a18511199b2444298cd2e5263142562e99094a5b719cc96d53d98e464f6288ec4052239530ea618842a80f501c41a4e4ba69a392a6bdcd591af557ae09395eaaa73049ca9c5011824e4f1ab22d64520215a2eb458c40ad1b4f54b2e568b98861d543c38f9caaaf555c78c568987aa) (ReplayFast.packedGroup 6 0x19228bdd1652a8a45ec136556f9072177429c956ea227582c41b9623025220f4b368841054a0c5498e883906460ca41bb9049222644e441b5113906655d420885c9252a444ca97883505ce0b5c16c95452842436c0c681b723be05c40348188ac172d6441b962302522b44b368841054a0c5441c883b208a291c73b8a8f154a295c52f931d107a14e4b5a913d2aba2a649cc95d716c2177490e8c51205a44e441989bd08225a8c2e493a5252a5b0c8898e6513aa23442c9826317be580c387829329222db47fe923916ea358cb0591831085588e41b966d10820a9418a90aaaaeb20f441986f10822172422e96ab2aea5564b119550ad6b5ad441e5049a5ca151c8875171a2e220e27b9c07b1ee5569620885c9222553fe4208315054a570c1b694fe9e8f3f143ed9550a43b20ec2ee853924393ebe41a83d70e1a51ac9128fd72885566eacd91c49bcb468c75a55d3aba627aa981c61d0e1a4c0ab10d1372c4244cab25c3d71f4d51ae2f084fb23c6510ca355497a3be42aa729c5330a41367641d902d24614c566a093149caf2f4c72b5661907a4f747a8569180f64f4ab1ec5e12c7950ce41e8129286544eea0c8b78a48b2f5472b4f5782e23e628b8c4110b923692977c1b121d9487641d84d30b224872915c6b72455460e8218a471cee45a454e8ab3159257d49948b79171e5a3c5de8bc517ae451c8a6915122b2556c8b093e91c3a30cc52b88371c4e39f4a89918123062ecc5e08bd3277e49549778c3918f645c47ab87ff23164914943913aa2ef3c746f854e38bba13f41e88e2ea4c3478c9304f3991923ce2b31d05f27a5568e8e291cd21dd594e20696529f0727ac7c189e8ab37103435b8696acdb211441b91392cd93fee20885c927353a0673c962ca72b478c9ca8df0a373503c0d596c2a8e30f3c3319276aaaf05bc75f515b82e23afa9cac3d50bba38baaa4d33f1be559b641b88452cda552441c9395115e0afc15e9129063240b48ad56578a7248e42bd5395906e21149ca966d2a9220e4b2b88330b9210443f589bd1cea314418c902d148e5254855917523c22b44a5f8a57227a555c8f0883328e246e48f088330b9210443f5918d2a8a3a041408fa30c0a3fec75f92e52b3a566caa551b9906a113c2f083d70e1a484c8dc54718b9210443f5902d107614e4b5185dd2d864a0c8c6954528e20a0426c95a32b0d555e4218f1d28e25b0c3f588330822210c78e947121fa3e5c6188b59148e39dc8b49147137a39d489a955d153e453c7398bdf20861874aab883513aa4634aa295ed17520a04b318fa30e3e1cec63d8c1f177a538ab2bc319205a0cacb2b917722520af415f82ff2d22598441a51778632595c19a88330b9210443f5902d292a42ac7dc91e1297e55348bb95352a120a04a178d8f0402080c7d18e952ab237d486d82630c0a367472950a5898e4292aa4c8332cda211441b8319205a11743789549225222bc41c91c12a2207d4419845d2cc5552641986f12cda11749ca8845106e0c64816949521563ee48ba91e10256552442188390fd610442e4953523825564b558f1d2a125b0ca88883b03ea583ca1792bd1d2a363c3028df5292e1354759942d2c96436c30f94831bca1bfc40086e90ca2204c902564b9bde37e4b258df09b3b17242f092951b3a0f44a695549908a20dc18c90ab025659b48f08fb9292a20cc378845d1d6620e420885c92a6a5564b5596c310763afcb0792e52a9159b64228837107a59b47d79494acdb20e43f58837108a20f40949395063240b441984112cda20e441984110fd620dc422883d02524e5418c902d0de23d1c89482bd115e0afc42190fd2b4a4124972816b1c6220ec0168f5f1fde07e4825940f26664cfc9a68ff7220e48e499e938b0c3a33e299ec8350e0e3efc99e5049908643f441986f108221fac41e8129063240b482488350e0e3c04af58f652ad6503c760950923a63efc70184cb1b3e3f727a3c837292a20f2b36cf0125d25254b2f884322520af415f90fd2cda3a547d48f47107a05ac9864f479eca3d1cb44883710660c6415f966d057a10443f5883d025240b47b2921f281e3d1c41a8fe51df6132470b939b1fba35ec41d94311ad2353ab44d40f106a57ac76095090e1a474c7df8e030996367c7ee4faf906e20f409482bd115e0afc1528fae9a9f36a47574f47aa1a3d1a824c843107a04a49e8950d1cce494c90f883b281e406c7af90e9273641242648df11a9e5a22ad2c843106e20f409483192822114422d95a508ae20d441d8df11ebe132429d84dd2736441ca0792391eca3bb47c483cf1c62406c28f802d2ad1562626f92a4abd720f4a3382bf057a44a4195883302520c6481695eb1e023acc7188f65281e3b04a8490e90406359c13782772b113c0604b80991f5a5252734c5c90a8e52ec94a87b523c636dc87b555390861fecaa94e7b9cf639a29cac845106e4e5489c88391e025b0445782bf057a44a418c902d22b5566ea389558a2b7210c30e88332a82456c41985c90822595ca168211281a564cacd515ba2b64abcb3695ab22ca417ca4095651a8e55fa8adc8331086456ca06965f2b35456eb31951b238148c642184df2d415a4682f94752d214e564228837272a44e44195395a72a3c0442296c1115e0bfc89488390fd620dc18c902d0822172422e86f12462)) (q (ReplayFast.packedGroup 6 0x4cb2ab6d56d188133e638684230d5d4cf689482a52125529ea538deea20f20d44ea92d1200d4cce20f9072a5bf0a0c96f5343a68620da9a0c2772681526e42387fb2935467697294a9233a20eaaa7c61d2a9d3fbe41e81bb24f6487a8c1c63726f14b6618c92d8a843477c18c830caa97211c3eb954aac8304c48534e259bee3b12aa5d19f210152ae9579544ac9b01dc85e54b79d6654aa74cce99200555be79f915ea2f709fc75996909b6b04848d48156aa5b4b2c6f7542da4020992adaceaf2b6a37d2769c8470a8e206c7695559908e151cb07c7db273541ae83688cf20d54fde423855127ed50de098830c9d53071475453f9908e151c9fc4fc1908e19a47e05457a40209fc1374f0d8a8e51e278cce9d1e31558e29c85df20cd497609a925cacef314480953bda77a31028a6c7eb257d5ad668b9527857e549a720c76f0ee23902a62c12129893b9e8718d77275141f6126824320f938be54c8eef2bad407e18c901e9c43177c710535f9d8a4d7a982c335260a49747ac552b852654aa92ec12f1bdd4256152909caa4f480475a4e81951e2a647408838a737420c47d9080a0974384467908aaa6f172422e90e09ff73fec41c5311958a3a0a952d0f711ae364a7c7cf8f1089595e6a084cb2cad3d3e01a827f218136768e290fa9f1f20dc18c902d1f1e20ec41c85391b3a582c11c8f4f065a20dc95288410fd644e48ba8833262244a42e4959d22e23d7ca9b88352a8a0a0482584591d394c46477867310721fac29c8335065a210c81688330b921044ace845d22e24c449cd91091c6650ac8e095271a963d7c30987350c9a47e47f586570dae1c1484a925ca54b3674a748f4eab4b569441c52a7857a0afc9004d9d908a20ec41c88471f1e15447a7832d1122210c3fe91a52481505e423881b282d40b681688449f1f3d3c7c7832d10894c364df89e91c4d3e3e7a78f8f1082211441b930d22e93e3e41b8f8f108a20f4152929ea0032e3caad52fdaa26411441c55e5abca20da7a7cf4f10764bf429c8838a5fb20dc7a792fd108a40046ce52fd9082211441e883b107214fc42382a529293d3e7a7883b25fa177480088430f3a4a9c95286771c5d4a969528845106e3b9c4208315184220ec800884325fa17747a78c5117be4a9c5238e7714ae297c5529169228e211c63d8239054a52547dc90ab15a220e4547812b208a5ad454e914d227a2accaae8ac9153257d49cc9151177a410c90588352c1259dc5d495629c5f20ec4218e2f1e1a0f547624ee7a002210c41d879d254e4bf42ee883b1086137c4018f0b0d3e520a7a7d2fd254e13f427d8e9c9f5f0a9490a52a58cca4a9a6c2c6e10dbe38aa97ed2fd200220dc422883d292a0a946ce8840a54301e495052fda54e19a44234f0d9076210c3fe84df1e1a4bf46b18d852549400641d90011f5e14e441c4faf9f5e0cac42254898caa52227d7cb59154a291c73b9169228e20ec41c9045229a2a3c54e8ab31592454c953866517be19a463d8667200219ac8f1879f1f5e410c7a785dd14ae297c41b884518a23b9c89c8ad12d6a2ef4419918d227a17245d4955d20ce2a6499293992b3a3084ab151b9a22620cc2ee940f237223448455677acee0a4c419945704c53dce13f9544a8af17247094faf8cce3eba85cc275052209a27a7d2a70cd2211a8a5c3d71fae452a81bcd3f1f29400641e88371dcf21144579494ac472a649cc52a7907620dc9538843108a200c26f9623205a211c7c785dd0aa23b9ca119001206e4a6c7718d85106a210418a8f4f1ac638bc94190b91bea0f64a2b81011c0a185474b8f7310653d3e42184fd23c63b147a750b99076210c26f88031ac64a0c9528df5225256e485c4f8f906e20ec41c883d1086200c81c912929294a9e9538bdf0f3e410c5238e7714ae297c552883b22d2451c41b884518a2588c19588af108e31e45b68b5922720c6441989bd2d4639d489e94951f7242acaae883d15a204ac98e8a9f0bba15449418ab3229e4a1473995f526522de48aa960917523cfc5de915f1f1e20ec41e85dd108e15443ff87d721261ca439393251e12172441c4f8f908230847c79457279e4c1c85c8b8f05b6557ca1b56099d1e5822abaceaf0a66408a729c3cf1ca6408aa7fc55121254a9e422883b106e588c4578847254e525441e5039908e14fc92052a7903615443ff92a72105486e99294bca54b43bc952921b1be9402615390aa9d0b576473f5267a4ce4ea288cc83513a64462789cf131d0950de5e294372011582eb36884129d2588e41b9623024a04ac759960aa22720f42e4845d2d85582eb368841054a20dc18a88392c163d1c5ac8a471cee45a48a38a8f153a453cb11812915a239cc41e931d14ae297c81691131086187481c9139106d40e641989bd0822172473a913d2aba2a6455a90392bea4ca4a7f86ff0de255d4b55845d2c1e3e8caac942d1d625214a968db529a553fe42082a5062a2a3c54c883d107220cc2e4841110863d1c5688c5116b240b461094ff177a45ec140942f1d2a1adcb498f791cf258b4aeb8b612ade2a9ca5b954d285952de41c883308223a545d48bdf107a1724421861d15a2410c5ac8a8f16da2de48aa8f3f22be4f3ca5b955f178a2dd45eb93e92c9a2ec45e08bd3277e52ac63d8547252a45c4aa588352aaa55641e78e252c82) (ReplayFast.packedGroup 6 0x43d29ecc3d50c721bfc30e87990ca6191c6ac867b1aaa1ba440d883d108a1fec6fb8313231e4f64aa98e471b82368426f883b259a04ec98e8509201220dc15493dd1fde50cc7e18832a59b194c323821f1cc25b3ca888d6b04ee09fc0fc8df5106647f4b294d558da63552929d25325ca0d54ad388389aab1e646ac86391aaa21148cb861d0dfe0f54b678319106d355642284fd107a04ec6ac86ff0c3a3554966884127b21fec33d883725d2525418c93df23de4064aa98e472c3620cc3ba850924623f0ca7e883aa5533ba4a5492a8a59b35548cb8639108a04ec18991ef0c8e194c10f9507107e465441b56cf8c8e194c730821f2d9d4f7e97293dea553406c954883aa7b344a4a4a8836ade71fec9fd88df21195a96af396a50cb22e026accd592de620da6acc6ff0c3a19ec4228d5927b24b326accd5910754b3669a8d37259a20d4238883d0376116c4198d53282218e46fb8799290a194c10f93c320fe20f4815909d1a2e49ec83d80a7014a07da83fc21320fd356669a8d37259a20d4238883d08b620cc6ac8d530c72187437f971323ca406c9508836ae2711c441e8d53026247e4a0590a69d930a1c764507f842241fab7cd6f910715c4641e927b29255c3e894871f242e21029efc35521194bfe21286b70ffe19a497f93deae1b516cab6570b908a0cb415890acae13531441b5707a9823db2b44c22b2d11551e41f883308ba1bc42e484112a8e4172b82c3d70f323b42792c7951e494f1e4198ea3278e37ca792c7151e495c0ea888eacae03048495a4e279c4e20daa09d413100a210aa17d42f23fa07d2b7fc837005a4cfab7ec83f1a7e3514757866921b951466a38d4525a2514441a56fb906a11443818f289b0f363c6c3906aa7b33b8c9ec56f98fb21c7c7314f65a81e17247b24e69889e39a2b7bd169148e39da896c83f0cda08eaa29c34728a55466a8c883eaad755ac42155438ada550aa9ad53510655886b1088389a9f34d46a751b9a37220f2899d32b226554cea998832ad935b2441e532ba65644b2a53d25d294d57c699595f0a60b4c1442256579a92595a9afcd3b26bd51aea358834a8e718fca39521ba43620f27d8c6ff1f613c9e7938842ac8359044224f4f9e9e20ca710ce21106954dea9b883cad675acc41e54c5a98a2112b7ac31910894bbe14592eea2b7456c4235557aaae211ab29d653107d40268048844a11f1e5c847537d9a8e4df2b79c3191089442e81683389e77211c79d910ea123211c84888f321015b16b62883c9e873d0c42351938466464a753c4fb1d4d496603a92589e7320ec79c910aa0d741ac41a504ba09620f2a20c66b2881468633591a09c5b38b45e656f1907a05acab853fba7f6211a66bccd719a64d0ab77ccdd19b24d0ab76d01b0bbe400ab75d60b23fa52b27c8ce031f223e2c6fa8fc51b15518ea31883cadd347146fa861521e95b7e01996de9fc3075c7f091b6a66710049995547ab42551a7f9c8451eb2223c84e4eb99d723fcab73c31321395b9638f93faa02320e4a69901121115b8e9728eb90f72443ab70d25d1ed94a664019298adbf08748ea56dd9c063df2ac6d58d106d4b1e9638df4a7374e6c42356db8ff61ab29f6c2a727d95b6641b8319006a0a1c7d2933f26b6075c8ef5261899e131c93056d7907a151c90d56559a8e5b4a6cacd952ca93ec6387870d1f6209a2716cbcf277238b2b6ac6110c9219640fe56d3906a3efc6fa842320d95b462a387d921215b3ea8881f6ad9b4c9478456cb8262506c95a56c9837649ec77452b183ae4ac2b63c31927055b1680b88dd1c554bb64018425287d362613d94eca7ef4fdc423506fa0de038c24c55e5906e0c64af25301908e206c33d93f7a7ee23e4980566b8a8e569e3ec9092a8a720e47e283451fba169485056b1908a04bc15f9116aa77211418982a524654fc69f88deea327017c7ab4dcd8dfe1fec30e867b24d953fe42387fd29fd541e18995069b87370c6e686489a57211418d90aaa0233f143ec9550a71b20f422794bca70b04a427f883ca63b4c748554e63a5ca05ac763557d908e14fc3fe8ec69c9f210c3cc94829d4f15547534edd908237cc0ee8edca03b20cc01880dd218157c689695d69ed31bfc7b4562ba3fa53429ecc6ff1e293bde37f8ef69aaf2f549df535d8a8e4d72743d3db1be93b3e3818ecea6cb4d9441c5509a0565422a8ec31919a63354a8e4d91907a36448174f4588e211bc88fcec51be23b9488f53c780c242fa67dccfb1be5364627f90a8a4b3019492c55ab90820c54866d0cd10815b063ec919f0fa5386602f90bead7720cc03b802910a24cdcb5d50ffa1fe38629aac7d926a94446888818b03222142ab4c5471be2467c2649260a6ab19ec9aa4f89907a478c8174eeda9023abaa8cd0232a3143869bc90e09cbf397c70d92609a9f136c9304d69a40e497c6fa543190365542868d40f0b92511c41b50cf907e433c868528595324c5c55a9284ad2b20f40d596949af7386c26f9002a463210c3cc92309c2f20cc20886f11d813beea0792e5032e4382b16c263206a5054419512d9cea450c52f95ef153644b4b1688389fcb0ad41599200ad1309ecb4850738a8a41ca76bc83b0bbe3b5aab5c8411a821dd4ab592f89b3f20d48e28e41079a41a28e9c311214d55ae6cd90faac4344c4b1055eb954e))) (q (q (ReplayFast.packedGroup 6 0x20d4421835122524b94981842d10064f94a3d9035281a16443818e211b1a146cac44eef954e3bbc5578ac5157653d4a80971f02ee46a49318df31c4e00ec4df81572d6640b42868845054a5864420503fa5ca482aa73ca57227a3de488c8a6914d626fca738835089e178466d903f24261c0c81a54e7abb220f46fb884306a244a481a8845054a2104972861510723c747b194e6ac4738c4b119670a74f19949d35435908650d442282a524622102a1ac83b02d62b44aeb8a8f1072345c8d78aa72a4a34045238837286a4a3c54c8aaf2bfe44f452b905f023e2a9c41d8a47106e2a6455797692bfe416c9818041255950d67358e7513aa26f498192cb1089416e4ea905b1cd650d2afbd3b72c4e57dc7fe5623a35e588aa92cd1725ca549473589d52ede549473a8d171cd627544e980c9019a26f4b9f8844aedf46bc42282b12416210abb6ca5f2bdd5cfe41b8cc723be4b22777c83b154e05e47775525a51e3a046808839151e2a64a92973f251e2a3c6808d1710722a64a9288372eda211415882a523be37bc18c90a704fe34a418c80291cc207dc7268d21040607a472c910b02aa46f2b9fc8451a2e37bcbb389bd148e5874b9f9723106d5d9eb0e8a47007e033452b89d5227a57b2bb2c27f28595db6bb68845106e345c94796f5107234045478a992a4a37bcbb291df2ecd5db642182b110895daeafa8e832e2e2b42bb3c837214e5d9c13092c8aed305f40bd8aa71ddf2aec7775767a05a1c3c1ec820f0c3a191ab95d72b108154960ba81712a495d961a88d0104f650b2a92d3992ce13a0641c8a8f1d02575ca92816b15a15d8e6208f9705862102930c84704563f3269acd351a7234f42aa9260aec344a415890f49aab3dbc1408d54a0a737d43319506a18343048209052aebf1fec33487d2aebb04a404993fd10715656aca8832aeb706d40de8850aeb340b4a63549d89fe527441b55a9ab5220f2babc83f0cca3dbabaac60f0c06539aba9cab315915d46423816b2e855d3e5348a6b0a6214dc4295087a10e2102ba6d4b32bcd5d2e0eb91f4ae931bc42088482ae8f211419a94c4a13744a481682dd21ed4ade95b91c525495bb60859068a0db076c41f5069906a41a48368ee32dd9421e9a6908711f2426ab43c77509aa3c8a720c835238a3904b4354c9906a177ca6452b98ee61dd495c546b906a1c0c2f0930324ce0f5c31c8637085251acb828df0a837506ca4a88369b1b20d421685df1b1935966b28650ae8b210c38f961aa5ef21141958f58a58f37d491c84250b19363683a87031b1a4b1a941c4d52c794be642088430eea35146a087fb0e3e4be4aa98d9b108a4a0c97b5743908e0ddc79d50a589a24292826c3312099506ea0d8838ae834b0490c573f819202fc4ea89e91c4d41361ba904cae7b1a7c87a541ba8362112b95d09711a6426aa0dd41b0a8e211c15f82bd27b9506ea0d80871065526e89488472936206c33d972a9b3f178498a4e05951e5882a0dd1292e7621040cd940d0132025c0498835108a506c7d68843108e1f643fd9091212616ac40888171c0a126c90190a7205a367a702c09701323eb4423867f2e76024c41a8f212836021c0cd940d1c0a21042e491291a2e480c8539533205a102c6cf4e05a7ba37ec6f883d32433486441a4d9f908620d43868d9f2aa55cee04b973b013241644225133aa02587a76dc8431db6135472790baa15b40b485650e581de0184863502b850e00d48d352af83fa4abc8155533ae0654ca815c1f92a2240ac87256f39d8a5bca7b1c4051ec544de7138a8f1cfa39d49478e81107244dc89994f5270e38149a1573b8336211418990aaa7d74fac4225739a05a3fca96bc2b125ad5af6a4796bcae6f20d42f0846924cd5cd6a1586ff0c8d46c6a0987fb2362211a6d4cda31b5215eab99ca6b14d22aec55e94f50b4a40faa85c3192a155626ac48842ae633e9c8348d6f1be9430e8fe81df1082471438f90fa9f6b20cca078fb521855cbeb949512ae5b526c421572ba386210ab52d5e72d4a2e0ab94d4f52e3d40be41e9487205d5bfe41b802d2dfe339485953c799b64f1ab93c6371ded5c9641a870d1c415c8e09592aca9ab504c3fd94d4ae4341648e45095908a0c4c84a571fa08a4e1c41d8dff2a0237ca76dc7871db55c76972816b24155c6e42188030c3a43e2767c42d10063b3a83ac835085a1c0c2ef846920e95c6633d96f2a54b4a94421505399ee414c8ea571782d6588e41c8a8f2c455c566f8861729cd4a8697285471d795c4e42282bf246541ee7be8dff1c594f0e41c87db08224422941c31b205a42b27b4ceaf0c2219947b44fef9fde211a96bc31925ad49e639b92789e1720ec78584251006137c9418d631bea471430a876caa4b20ec55290452a49406642386752a953fbe8cf87d92121402618c9700a59b0c9c1998850ab370afc75956f9908e19c4aa54e61863200d48204d55a1ba4a5c76f90c29ab3407c41b53d9908a4f6418c8836a7b34f6442083d50c721bfc30e87990ca6191c10f8d590cf63554374881b107a1fec73093d910821c7c1ea86390dfe18743cc86530c8e356433d8d550dd2206c41e88450ff604ec853883706564dcca4192310a1220ec8ec96f929f9398673096cf2a2235ac13b827f03f220fc41991fd0fae566c9748836ab3719a4421871f2b36) (ReplayFast.packedGroup 6 0x4e8e4f589e9276e4e8ca59531d863220da989cd492625523693d948c9c67211c33493f89cb70ac4ba1558b8bc22064400958aa3a70c948e9558b8f2e562aaf6c83f2bda582a8bec3d722f957b68fe8fa2a16720dc0908035063253140a690b29d33504c3ff8e989f1309fca785041806a0c6413f90409e1f20f47878f88ae2f04a47a9514ba3be429a88cd2852be944f6419845d2b29473e16482cd2b8d5196a328d9099f31adc67c4e65a35e3af2740c32306522142ac6d58d1cf938b62e385cf10a53cae4218f2f1e5539c67388840adbb5b7471654858c3a1e64a4253758c3a4dd28abc27b285945568aa91571b2e2de299cd339106950d6a1a89d31cd64a3c7408a471cca20dc8e791749ccb295c732913d22325a8c4df5435a39e20dc8ba943513aa39ac9478e8122965c5c52b8e65148e44f4af692d11cb6117441c85c9106e38cc8e7931d2462210298ec845253e0c5498e96c2a29750d44ea8e6b251e3a04b8b8e331086473c523883725ca452c52b8e65227a177426f8f792bda29a45359273250e5a6c03d8165107221147f9902d10063404963888f297e04f430a95b92172098c72782971082540c85b514b906e473c8ba5435a86a26fc73a928f1d02473c41b914b1c6650d44df8e75251e5c5c8e788371086521c8ba941ca29739948ba8a5699ff0f5c3cc84fb23c6482e38386192856191aa1ace33286a4b949058842a83b1e64a0e5435a39e20dc972816b107220f4b5984ff2869399641c8a47106e4a3c89e95252e663de2719ce33239e3fcc41b56239cea44f2719ce332c462754735928f1d02053c5238a57227a57b49688e5b2e2e13fc7bc88390b92066441b97332a4a444c97285dd1cca33fc422812b1d69588e71991cf106e4b944228129111e4c74b1196b31071588e7198837108a04841eb8129107a17848e7888f263a40b4a478a57025633fc52392e5106626fc73a928f227a3a04b118f791bfa29a4943813f028220e4b9995251fae452ca2192c90e0e20cc8168eb300f6361437186d3085a47b4a25906f0c22436c86291fd241945f638684989c6720dc8e79434ac3b211418c970aacaf172420887eb2cad34064228319215550d6422831921554b2603d8eb4a2bb54c48ae55f388ba57ca68bc45d297942a642283192151473e8e78843056221128e7d1cf1bee345c41b92c9286a274c735928f1d025c5c41c8845054a04ac4208f1d1a02587441b8e3326b620fa680c319214d38ce719966ca86b473ca1a8ccb1a02417aa1ad1cf1996331c41b802d286a45f48ef8844a86b473ca1a8837005a4e7c9648d17148e1e641eb8707108a5c8c18c803f03f2295c7288837005a0c640fa82a5108204ac97289bf137a02b49c89367107220fc9a685c908225892728ce75251e44f47408f792dde49cc7fb8e50a73f332c6638837107a5c5c9cf938b251e032c73a969513794b268e78ccb06a2340496491cf19963404a7391cf108a50d468b835104c620dc0959139255a0334b0e52c99d024a3c73a9765137950d6a1a8841054a2112a1ac845148e2754735928f1d0220dc158943514ae44f47bc88392e6648c4a92c83b154e05ac5478ad11c5d57feaff95d6a86b20dca1a8835239e00a46658cc71a02529aa1ac9d5148e20dc735928f1d0220d48e795ed227a54c452b51cfa39e39ac4ea92e5108a0ac415e8843235e482a8e7d28f2c460af44224d17a5ca345c42282b11086473c42282a510820ac442194351a2e0d44680883725ca331c09595251cd639d44ea89d3137e26f49c092c9019a032c131969510723c747b1942aaa4b50d49478e812e2e549456895d7106e40fc01497672a4a4a3c422812b1bee0a9442082b1108644a452392e510722a3c78e8a992c9a211441b812b1bee291c18c8e23205a055452b913d1ef25ccc5628aaf1ebe2a9ab26d2c92c9a503441a89d30bc20c64853902d261a42cc0a68a57227a3de488c911d250e5ccc4df8df1158a52f46db8aaf0db24adc55351cfa35e588c9478e6b24162752986ca47106e028404f930ca23b20d441b8f7922325ccc4df8ac5297a2abc36e911d154d3d7e42184df250e49cc78e918328564c3c7af91cf2bb238cc836503faece5494422883702560a9442082b11086291c97288332c3a117481f97672a4a4a3c422883702560c648539399106e0c6466f883308ba58744de928f02560a9442082b1108647f41a59129148e4b9441c8a8f1e3a1724a5e8a990dba204c40c9769266a2754af68e27227a27ac9db962714ae57e47cd814d02a242bc9a8942b21f6101491187eb1c3e20fc2be81db1a12427a9ccd399107140fe41c8f1d0b9252f436686dd255a00fc52b942b227a101491195ed1d8212244ea5399a7322a3c54c4d099a1237ca99ad2e51066117441c94bd0dba1b342e482a510820ac44218f1d2c3a50ac202922309124cd2bb3cd171a02539c42288370256345c1a88d0104c64ab4bb29766a9cf021482f961caa4b21141528841056205ac918883aae2f20f456997172bad50d6a1a82b1108950d64219435106a5c7468b943513a639ac94796231d02587452388352a4a47f41a88837107a2b44aeb94e7106a210c81f8d191a364c0c0218215066a211281fc843106a274c735928f2c3a40fc5478a99107220dc08f9129148e4b947778839106e047c41e961d0052)) (q (ReplayFast.packedGroup 6 0x4cacb10536f8e5e4dba828d0511089474e8e98844ab7305acadc4e519ca2210a7d7cfaf10895b96b728846abe757cc41e4fb58b923ed2b68d6d1108d5a1eb4388429ed335247b450199a7640629acd35910855c66b8c8846acd759ac4234f019e0221129afcd3726bd42168428846a5874b0c4194d358e5234d2989cd4126254a3ea059232aea73e9cb5e557d8e3e55f2b7ed30b29fd44668a79118ae2f06acb8b4e3babea38ea88cd1191c75599641b8a471cee45a4b3288392dfa39cc5688ad322a6291c73b9169151e2a749429753251e211473589d513a614e441b81ab006a41947e45665954e5994739915315a220e48598a471cee45a45478a9ca1674c5c5598ac92e6657bc52f8a57108a20dc0d590b2a0cb53ec423812900f20f5c2ee81ab20ca525489494c725d240b40a6884323ca5c14a7187fd0b6a4f7ca2f8ee528895bf65238e7722d2451c8a78a8f153936067359142ae030ac4b80575390762a948229752accb451c8a78a8f15395bee77184a32df5429675180baa6ef1874b6d5405a3fa3f7a866d40f0356412a97ed39510755c1627d85e12e094d9641c841126c944c689892fc9dd740b41968eeaa23b0a8c88e8ee0a69722ac95b9058a2970c648a54ed18ff63b44419845d089e115422c88351d8a4d2c2d685b3219a3bfc3e9940526ee1f5c8c6883ea6ef21041528844a80b4d2c2d68ed1106616cc22e940d280a20fc1158e44a80b51e4420940523c1433627d934b9da220cc22a84591d8a21149a590cd05624dba866c8372696155469e90cd107e19a4422861d1da220cc22a84591d8a1feca068ff32c1647f49bb90a52cca1f5c6c085a9284a5bf41e78ec8a6ef211441f8841062a42aca5f9599247a20e2724ce4926ed4d2e41b8ed11066116422a8df1108a0c649a58353046e42b29a5ced11066115422c90cd107e19a46f8934b0c0a5034acc94af10714d2e42088391da220cc866883f0cd2211484a82a527d650343ed8411269652fc41b534b907e5664af650cd9da220cc22e940d0456391288ecda12aa54dbe26d9358a1cf357c8734e39862638e49b753a58f661ec49d24f4589fe485441b4d7584fe099a768ced11aea211441b8f45223a1c3c8668845269620dc1528315215535d633d867f0cd2510c41f918d106944769a58845106e0c5476882a50c3a44743fd86a31aea354c6ad90ab1be237f48ef4d538ff621149a588371e8a3b4488e82a51aa60a9490a923b1fe5354e30e86a31aea1e6418a86471aa642b46f850cda97e40d2856cdfd23be42aa7a2d34b108a3b44152911d0ff6206c234846f08e21bfc9bc91831e8a20d47628dfd215a151c41c50ada6a60c548ef90ad23fa18747e28747219a42eca96945d89aa492e6b2924a9da31fec397855526963b44a2e88451a7a34e415287991a9e136c9a68e4725660bb43a18313216d3b46397934b0c3a1feca06881b0b6616a43df94e90f32136c76892b30a4a0f3c6d58f9d0e1e09fc133534b908a1feca0688410e3e4d2c3d887c1103616cc8368dfb214a515441f936d1b6e51f438f831b28063a9aa3ed517107e18741e78837207e5bf26dbc8452696206c8368dfb26da16cc2d487991da245d441b4d81863248ca836c61d0ff64d2c3df906d0d4635d493696db1b02206c2d485b3102e20443d888410e3e4474a069455107e545c13f82651b6e51f43cc939923321814910909725ea1dbc982947322ea20da982c3cf0c924c147c95399a88637c441a8d5b1aa63e24323506da696206ca06870f04fe099a6c0c8452696206ca068d81108a0afc6958125106d36069b68d2b106e04ac75a523ba97e48ea9b6c2bd06a65d929a5c8410e3e1fec9a5866926da20e2b7ec6691bea3abcb7e8d810d4d4d2e41f8841281a4d2c41a846928a94d2e3fd918d269620e2753c4db1d4e1cf495955eb908220fc0ef822b21fd51767e2945d2ebe20fa97ed2fd2bd54ade0ef93909b6f0d4c132511da23a3334663940d1d693b26b9c8ed0a23b37e42388ec5223a20fc334881b0ff64db441c511da23a37e42388ec50cf611a441a919310764dac02f8cc7199a3a247648838a23b331c666940d1d214d768fe93f0a07b4edcb13903d1ff942ee42090ad0eda43c417690baa72b1e649ca534b88de11c4762881b1e3a4d2c9ae530d9f7220dab7ad6f5106d3d7e8fe960a9b1720fc3eb86051b15388e42282a529294846a309210ac9b20f48f196b2aecf3f7ca6892df04d940fe8fe9138a9cf211419694c4ad2b211c33487ff1e854d7e69e8eff26bd5ceeb9d940d1e11552641b81db0632552272dce5b108d44ce84588d120cd414618a812120a1565eacb8846a4d73b7c02f94ad10714cb6a89932d24d644ca70cc833240238629c5c83507a2178490c4d659aca191a8e3c83b0a72177c8e34f7b8e1e3c7c30e8eff1ef53ba65348a6b19ae14d496952e1a5c2579aa08d41108ba3ba2b12cccd198e3a3c7224e5189be393a8c0c2b106c55586af395611b2e4602b48c27f2d214f8e14681b127c548f641f866924794e7e4219477106d4316423868127ed4dde0469377219141be3fd966aa3db3f141b68f42ae172114090970a9b0b1c3c383826ca593416490a50b9906611748e04fb7908e3b4c47d9416a5874b0c7db55b9a5ca5acc41c573d8d425cf2680d1931f593de6a0987fb1e75) (q (ReplayFast.packedGroup 6 0x36bc2888de124ed4f0e9af92d5046e525c41b5365906620e42e4854726ca4f0ca558efca5ab34ec69e8db32992551496f94aea8bb18643968d371a7a3b9431b87990ff64d6437f945c9f0f3a047c3870f0dfe3d9e03d8d749f0f20f476887990c323e1c1e78f670e5a14449ac4f679ece1efc3e292d50a1638aa7b3c72d0c323d9a7c3ce811ca21e6439686191a7634f43238649285636e4a648f73290e20fcb6d8f1526b21adc6e18ee31c36137c6b8901b1f0d3d9e3cc96db1e2a4d64aa984d51de13a0641a870d1d02210469d8799106a0f5c9058d370c323d9c728872d1bfa58043248db927d64e147e194bf106d3f0e7e1827f285a3ee441b4fc390663f0ca4a88369f8720d4adc83d70f3220f476885e1291e3f0c9d28dcf257649e47d04e819a761e6441a83d7241639446fe8e810f321cb4aa987730c3239443cc96871bfa39a411b957f107a4c6c98e90aa9cd339a441f86691a761e6441a83d724164fc4387826d25be3b2a9f8c7730c321e64b43883507ae4fc47289495106d4fc69f8883c9d0320cc7408237292e20da740c27f1d013b2e41f8605295e20e2734cd3b0f3220d41eb920b1ca218643968dfd0456597c13b826d0e1e58043248e811066505473491d90bc220f478088369cd337f469d8839240639a4855809726353a06a168fb9106d586e33490fc9ca334ec3cc8e51106a0f5c9058619054a2104b4382bf0e5a37f433f87fb26061c34b0d8db31d024f74900883d27e220ca740c3532cbe0994140827f106652bc41c53f18bc24fc2728c619054a2104728883b057e0d341aa872d1bfa4d647409129108a0ac43cc8d3726b2554c1a9834d06aa0afc152884109aa1e6430d8dfd1d9619fc3fd86370dfe492a765d05f0cfe137c41d87fb0f32186c69e8ed12cbe3dcc13282631ef620fc41982810e1e47143eb8ecb26e20f3c7f486b10c92406c9048e112ce93a0641e93d1037649246bd80692635394642187fd1ca149369268836a77744a438f911727762112b5dce7d1e624edcaf45385a70a20daba9c83507ae5d4c99c53f1906a113c7e14d2798821e2c6214d3386320c328e0c32b213935468008d972ab540d6040932ea7cf291c73a51e594ae4792aafd6ad2abe365e6cb8b74ab5737bc82c95aaa8b30c4c10b81dd03f15b9e151832b2dcd55765239134abdf07748b255a3ab46210a73ace752bde5574a2c96229ed71c3c133543f885a50fa76ed015277d3e2e7c58edcad6f2a3c41c94b52bae41145538f30a9b33f143ec8fcca40b1bfc9255279a8260ddc87b4d779da252ea6b9c68327f54efe9df907b17a535e641a89d325f6401a971d5ef25c639aa683d5e51a0e4d9aa45c4232915584e41f87eb21b955d635a96b92ae9359e8e58f58ac7b13f4b1e53df8e3e211c89493df1bf220dc6b38235292d359e894875d0e3e211c6b393df106e2114a3b8ff305be0b8c1709613107a35e46b98d771bf249e43ac910d10723f1437f8fbb240a2064a6c5205a90e525c8db883f2bda1ad437786d3232a1b44a3192051e2d4f7e93c88450eba1d5c89491cd27be0cacb2453df9fe620da93cc83724f247346fb871f108e4f7c41d83772d6e20f46b38ee30eba1d7c3ab8721225251dc7f98f6b05c60b841ea91e30a3a4f9c80d883520064b940b791af10723acc86d9545221a091c96f883f206a191c6ad8d511ee6470293ccd6724f2359c6bc8d731aee37e438f884727be20ec1bb96b7107a21147719129264634cc693871f108e37e48948235292e20da693d5452aae443496f8d2710723f1441b8ff306460b8caf6824704e20d9c9f896bb1d021724a9e8e1ea4f310a441a4d33a2520b847f98836a7bf359c9ef96b7107a1c8c3908d3324f24e529efc42b239949e68948f6b106d5ade8949495106d565e7029316a5fb503c83154c1907a13f4818543f8e1a50fa6b3cd6722523fcc41b525da4ba53040468262a913522491c53758cfa4dd2a9ec83b036e54f26b3cd6725fa1c7c42395972d6e1c3441a918d25ca0b7c894903519ea08d4a4b88369acf20f49748836a06b20fc3879129221a50f4b1690351f8a20e496f88332382417420885c922e2359c93c8eaf29b94bf637f9596ad6f44a438f88472d6e08dc11a9497106d565e3ae87590d460b8438f88470eba1d6489482392b2e46dca1f883eab2f1c7c423823922520b7c422832d0e461c84acb8df9292e20daacbd1cd1bee565c73292fd1079525ea4b8844ac273b8c214842b106a20ec0dd816b2005525e18c94969b6b0cb46da4cf199e2584a735ce6b2bde5574a2c96aea3cb360452f955d148e5aba88cca47226945268a49118accb2d64b324e3b9cf238148a793171c7539a6734883ca4a744a4929555f9722557ab47cb912d1d556e5c8955aa2ab2e3cb475419a8324552859d41916f54ca699491549f934ca45bd4e83958e3a0aaebcac72bad5bdeb7b8a9ca0cb5bdc54f5147adee451a8b4d169153938168b48a9e9cf345a48a34e279c4e39e273ece271cf944d67138a9a9ceb39d489a51439cea450a735ce6b22695d56baa8df0a6574cac702556b9a8a55aaaa1c56b2a854476894911ca297452c42254c9a85646329b6c2bf26d938666678e189ccb3994423548d998e5232b79d6f3108d4b269648844a41734f49055183a3065322aa3d54710715c56a159714ac43) (ReplayFast.packedGroup 6 0x77c8d695aa9ef744a48ba4e559abe3ab2b68c8470e3e5b42827d04f18a239526c5cad328362b42ab6d6272c2d342e0b58d0a9e9320d403380db1e914e2618c82772711338641980350632398467081f6aabb4794aae55db854a0ac4aed8840a9eb572ca8094f529715456b9495149f773abc7dd53b393aa39226bbcd7710794efe9df8c24ae93038cba4545ba8b64ecc25a956c9b672abcb5b4eab825620dab70c1df03fd5cb689482a32e59449e30c8d64adc7504cb7191271e7555ae41e846920614d968c988349d533aa441d4cc9908a333466481252591428680d85dd21414e6e768939a9f932d847e44de590821c8487d5661862a5982986d16722d5598609592e6ac0352fc973561ba81a0992724d6231e62544c5b695cb274640128bfc83d0a8e5acaa2ed45d22fe53a442055eb908220fc1b682772bd545fea2e8dfd22fe3924b0d9601106a5984b00883522fe4632b30d661261a417ab30c83f0cd21cb4a7487d70c0a20ec0e28dfd0ff64c34b308de510664a5ca128eaf26ca55acb70810f1d553e8e96f82771f455806b0082b106a6586c8bf945d0e5a18646d9883f0cd21fec6c583d71ef5362e13692df1b164714ab990f69b67580415283531b66586c8bf945d26be44843eb827704da1c3c7bd86451a794d7e6d9935eac0351749198319106d44866d9917f107e08ac13b912104d936ce8bf8db30c0a20fc115827704da1c3cb005121a6be5174b0d870f22423dec32294e91a793c7e5b1900e9a7b1cb469b8d3d1e3e108c8e290972aa620dc18d970aa2431f6441c4f7b8e1e586c724883b28ba1cb430c8f7b057e04bc0b791212d624d343238db91b6634aca7490871f3e1dd43d68f9c9ef73dec6fe945d1c9220ecb308ed10e1e586c8bf872d0c32463413b92f110661e6432486471b7220dc090831922ea5314b0e8fd506aa0d346cd960b03b64cec700849b2dda37ca99dd1c52aa5366ea2e86190c9245fc724883b25e220cc8c68dfd2cc23b446cd8e0109364cec834810b1fb1366eb0d872d238a554a7bdc83f1eee1c3c69b8d3d1ef65174a7487d70c0a586c3968619238a55cc87d8dc3106e37d4090961d1b363c8ab0dc7992c355ac681696b0a5e308ac6fe8f86aae740b4a628836acc320f40989660ac3745fca2e86192c3636e46d9957325e255cc41f87d72c3636cc6dc8e49107645fca2e872d0c3237f46b78d610c921c3c7b38dd31066127494b883524ba56a47b6911506a634acaa986b50e161dbc7cd8e2d10224ed288acdfd04c64c3482f52f1a5e2357c6b586490e1e3d9c419883722ea0d4c13692df295e20e2978d573107e392441d945d25e251748bf9573107e37f47688837063245d4b8983531f0e20cc88a85c910714bc641e816b25e14d96768835726c93d9e3878f670e1a20d2978d2f124a155ceb0d8db31c9220ec8bf945d0e5a18646fe822b231a09dc722883504da0f3438786490cbe196c6b58d6f2ae64bcc18d971324663e1c9ee82b1106620f4a0a94071e4a3cac88a52f38fae53a43968dfd1a6e34ec69e92f3212e4d349b6835522ea20da9b6c22b04ee09b43878e45231a4bc476891db26da172c41c536da22a455c9b69120aae718648bf822b04ee09b4387918d106a0f3432486631ade51746ff8e491bfa4cec18c88369e57173c79552f1907a524c978809b2ae54cee115827704da1c3c722918d10765c4c919933b27063e1c9ee834906aa0d3466f8833107a3eb4a0a8ce719da41a486790a3021633eab0dd17f0c323594387961b107e08aca0f4e499c9234f469b8efe9c935174724883d02621ff439686192a763db487e82bf02e643ac69595b121e220d470d90d3269a4b7441f822b04ee361494c50fd9c9220f43fe917f28ba18646fe93dd2cbe20fc87e92a5106650fcad8883906ae4b52a1fc6191c9220f46fe917f0ffa4f74b2f883f287e20d2724c7fd22fe517430c8dfd1c9245fca2e8dfd231a08ac13b826d0e1e4ae40908836a5734ae44198f87057e3ee441b4e49907e1f5c98692a5106620dc8ba94c506aa0d4cb368e49287e20d2724d05f2a62098cacc8fad0e1e3922986c2bf26194a96900943f1bca20d295cc8350bbe3b443968619257220dc18c91ff254a0ac495a517fa8ba45fc929883b1a7a34dc772945d0e5a20e43ec936b1eda3c9a929d45d24a6373409893691079373692986ff1b9a186431b945d0e5a3d446fe902d2d6259842a388389ea335948e295530562480c95a5253a4a61fec30c86371a7a34dc772945d0f62206c7a8883d2a7648bc907813125f240b49025253a6aa20e27a8c83d02623d446fe82bf27b93c9e69e8d371dca517441e813110761ff46fe8f27205a445cb5892531d9e20d2793cd371a7a3b943fe86370e5a18647939204a4a720f49e89252a8bb517441a8e811ca220dc69b8d3b1a7a4f0c88f91fd10725aac89c8832a78720f415887fb231a20fc3348ed10c3237f47dc949720be331c11b82631d6a3a5c9b2545d9d0220f472887991a760f5c905945d0a8e20e2a2ec837056220f4a438dfd1f72525c11b8f8710665acc41c4f8784fe50b2740ce5125d220da728ce511d02525441b4e819d0239447c3867f106651746fe8839278620f44198ed11072151ca5e8811102e172439693590f32554ca2e91fd1b664634b7a9487107e5694a9a90671bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f41365155a2aa365cb4754b993d612dc4f44d27a77a349c42955c7806a0c740ec95c6ac3f2abc89a961f2bc54b865b18b7525c1336e419803504fe0764080920121814c4e55e93131575337666e8cdb29713d2669f8d412c0545de6a38d492c0533566698cd52971409e8138845024220da813d2cf108e409c33f868122ed409e41b83d7259e41bc419883500f60f6481381c51e922114421810f208236d2837c8470e3e41ba7f7c8470d023fba8decb592abd409e41b883b204e177c96788470fb2151c1e683d3117646f476b87ff085a48a46fa86111db23bcc3dd8eff1b9237442648f6120a243ea75ad19f2d2946f681383d310764b3c86251778a2e0f54ab45027906620d441d92cf108e1f64980902710764c0403d9177108a0f648de502790861c7ca7f86831ee543164238547218a3fba8ded1bd204e3a428bbc8470fb220fc9dd9694a0a3211419682a320a15b4642387fd2da14b3e1eb8837259e45dc4198171106a56ae42291a31f5a45d28bbc845106e048441d90252461386620f840320e548fe9f48c7b247d43968728832a59f20cc1ec92cf108a46f441b884522ea5ad489c52cf879e4b3c4228e19237645dcad591290562199475a95c909923a7c6fa9681205a531441b55aba2ea20da8bbc8371c324b3c4198835108a468c8dd91751f5a37e48bb4e19908a210c8128121106d4b3e41b92cf107e0f3470c8834ac3f5bbcb0f52cf906e20fc4198845259e08acad59174a59f20fc41992cf108a55cca298121063200d41ec9233214e5b1c15e82bf10660c649778035050e08ac8da8e8b28ae06bc68f92cca59f20fc967884502420c64ab991c7238a480a967c8351c3320cc42291a3063248cc15e82bf24023a2470c92cea40720ec30e88031b8b37149195573908621148128121106d407e158901e9dd70cb4699c2b11a6556ae15e82bf22ad3866419807b04f60afc7d68e19018635329bac80308564dd2699c1211a655d26a94970b908a5c868e590249ac3211c3fd9240a16b544485a5651aca25ada9d3d56117614b8e52f92e2a3e720ec40191f2aa53210ca94883f274e211c3ed85470cd21fec94d8f43108244a48e453a7908a54a441f93a71bf2468441a883722ea54c47d653a7908a54a441f94e910824e9c42185c9106e35848bb4db3954e36cab35c2a527d554a62e4952908aa21148e584051bf2210cb35952908aa14642a293a70b9208ac722941b0a1e419ab35c8471e421a0441a861d108e1fec42291a52cd621048e483131eb65c848ff909b01225c2c88e8e291f3954a642193a72a52211c42282772e92503422c8e452c4a3b14114822f0ff63d0cb358fc52b5620daba4d529108e2114421851923964e9cba485c90c3a1fec77588470ff621148d282772a8a08bcb35884123923d6c81685171dc13bae41a870d079a484c7758841238a55cc9018dc5a136429a775c83507a60f3438688430ff6187442291a523923d6c816909b1dd644746e28f9d1b721a0c6ca973b1c895d26ba38836aa534e9c8c683d71069371641a8dc52a5145de1ea91769e67506cb2f53a7a74e3ccc42394e9246221029d3c50f10763ccc423845d0a3217241ec93a71bee352c1e983c9106a5d2441a85c908ba211c41d884304562114a74940b108248ccb899129057a3eb48d7905f232601a430e8f4b21923b7c8748ead0da612c4b6291c52c8240b470d5749907e1044ba4959500f63d2c03488451f5a4a3a70dd5db24f2386ab84d70910894e9e7998847274e53a442088450db6204c40c883b08ba210c28c85c90c3a5aa483392e50a861514a6991cd2e2a37f48dd883f0456145c3cc83cf1c9e550479a957b2dc64c3c7cd873f057e520c20588371a7a529ab54c8430c3a3ccc42393a729d2210422e86df0da620ec2e485b12836145c3cc83cf1e3a393cb54884702d621140dc943910861874a74884104563de489494d9244647eab54d6a92a823dec41b5223908a04c40b581b9108618741ec840524463d8c9998ee31eba02a472a91c5240e59ea9d3c5c90a3211742e185430a8a50aca698f33108e210c37f9397274e1ba437a88452bd64734baa97150a2e141c3cc83cf2a82423c79a91011be93cce22e88430a3217242a3881b1e66170c09995ad2e32469442255ad9086514ca748840a40f502c8ff4d01a34634028fdd7150e7e530a880cf9b220247eaa29c54710364d5270dce1b1d51520e89488432906576ca09840b24263f340e2806928a55366421948328263de4a6c9129240e576a9afd5e326bd44062cf91009ac321047bd87eb0cce18148ba929727b6358475753a78dfe50ac9d34ded9bda56b2668ccd12c1134aeaf3968ea8db3dcca3656b1aa9a51b2a8ad3072a294d7e5538aaf26be3a0ab4cc2772cc53fc67f88d132d31557e5b0955ea8db52ac8744eb587a63c62af5c841054a0c4caf54db3abc636ca6afd5e32ca14d0e12c93429ac30afc15e8d611abe0f3441a9531231a417cacd8eb5107e5664a36500fa01e5582b54d6a9107d5966421926d2cb14b36966837306ce3f32b85c3cd106a468c72acd611ca9425e8fe964727b63abab84c3352e1134f601a9702a2430aec732555fa166557a9afca8f1e6155ce42292032465409642282b120494a7642282a525395d26378845d0b925d2485c513d806a544489e55ab9082) (ReplayFast.packedGroup 6 0x2ef46198bc122564fa4a66916f277e35a2922cc3310864914a66916f23f239ec81a90131892312c6208c43252230dc17a8c2520f638226c3d16b1b0d4efe61988431892312c6208c43252230dc17a93bea187430caf586651de64934423881b2ab1493692694e910813bce422924d1082210c15191c8ae93211c40d9748a78f211c3f98e329f17210418e8f8a99b333649e355eb908a493442090c32bd6151cb9691c8a0530c4c8145681a06a3c4a6b4d1f91ad157ae423924d2bd6211291fd15f24b64f3c91f4d87a3f231246b4cd691cf5430e86188451b0e493442096810a8e1fec33487db267a4722b40d24d108253a44234d87908a4934420883f1b0e08b4b404d87a49a2114420883f24860204b40548ba2de522a8b6d17322d935a68099034ad034d2c8e453a9a2de4dfc78d8c30a4573094915561b96b24ca2861d24d1082210c42282a3239155969e793e922d65334a45d173189245b673d9013227d38265e98e08a4ab49548b64d9da4aa30ea9bfd37f22d948ae9bf8c3aa2572f1c5ec5163978a458a8a7cbc517b139e673c914ea28f451c8a7517398f245ca8a0cc79228144fe63c913ea3f331ec8b9542d98f6450281acc7b227d576e89495daaaeb1ac4aba4ccd999a40d26b9cd73108d4b3e967883c9a17342c41d5661acc22112b96c2a52e5956feadf883ca3834704422548d81165232905cd3b2415406611491b6a26744cc41e52e7a5ce2112b73d6e71089389e89a8e26a6df4dbc4214f699a863da269bcd37203147be9c291eea26b39d489a543785460cb4a1b54f18b92150c94a524da49a2112813cf3f22c14f2e0d78f4eae9b5d345d856e1863a5b82a8ac2f30f1a4054a8a524da49a4f2c81394f12e8e20da813c2a50546211c4218547253553c692694f1108e151c94d884329ce20daa78d4f1106a49343f593cb22520af415f82b11086409c41b8121207e4f6ca1693cb22520ac4421924d106e409ca7888350e1a199481f81210c3a1fac13f8035063253140fb91ff23f21924368912b0cc648ac6ce542d8c3a1c3413f8035063250b40fb91ff0cda1924a4586632ac949369268335298a20da926c8370242493430e94f1106a1c3441f9139006a0c64a7396c723fe409c324912b0cc6430c41b8319107e00d4b638121249a1874a73902729e220d438691ff0c9244ac323913903ae09ec9e582bf04563e1cb0d93a90a865a043f385cb1ad1430e42387d92186108c6c38ef2a49b210ca738836ac3711a4b0d52cf902e179c87153cba2ea20daa78d4f1106e4f2c42385472536539c42153cba9e220dc81f93cb02421fac03d92cf227209fc01a831929ce49340fb8843204e18746808f7b23fe3dac32495b70c8e198c8ba82a52d6a4f6c33286d124193dae37f8f6aa9e34b3c41f94f1108620dc9e58d592272075c8c98fad292d3566423906f0d06514c7b954f1a9ce20da699cf212c994b3e967883b1a665d24a788d59106a20dc80f9527204e50026accd3329e220ec9679749249b49346ac82bf22f553c641d92cf1a665d24a78927110764b3c699974910863bac41b5749908e1ffc71954f19a6620eca78883702425d2430e880304fe3bac7bd80350632468c0fb91ff0cca1bfcae486632cb153c64218eeb106d34ce967883b107e34cca7888350bbe5b4441d883f1a663d6498091cb1ee15b4642190272da2500471a54f184f653c4b4493009a6720fc13d92cf107634ccb68974904563ec4710883b1a664b3cb6888372e9220fc115827b1f625a82710ce212e4a5034b2f56a1824218747b98eeb063247fcb50864709ba460a699d2cf107634cc41a90c510863bac41b50c5a18a0f4c23297249a6720fc13d92cf107601ec699954528aa08bc9fb4d339076210c980832d1a6620da967c83b259e4bdcb83883b259e4bdc41a842d2e1618743868ec3268e20ec97b8835085a4b3c30e870d1d865c2c19692431fca359a9a3d0272e4a50347225707a4e220faa93d24d1ab20af4a935271a4e220d271ac27b04565154136940d1c694bde41d92f72461468e29c929b23463dcc11b82352b36525c41b52f7ae164b3c97b883b0a724a6cb838f72a5ef5c2c41f807b259e4bdc423906f0d06490a97bd70b231a20fa7acc32d0a723d6415891cb25ed3d6642387ff0fb2472c7ac8fe522524d1c84952cf90860cb4a628836ae171b8c41d86db2e164c0430e88371dd6531481391f8ae1720ec980970b10855d26ba492cea8031c0c71053a9906a11a418c80350242187437f863928564ea49ad902b2d8e47fc7bd9397280210a43f391fd2b6e19248f88e86a75320d423483190242187437f942b2d8e47fc7bd84290c924ea4330865d23b535a63918837063200d4090861d26b640acb6391ff23fa56dc32490fb0cc635a2b40c72306321874b6391ff2b6e5a043248feb0cc2476cb984d01a34634047dc974a9c4320d42348e20a307460ca158df92b553fae41a8dd91fd6108c83551db906a17648ed8ded21ed36d65b689d5106a36d472450b990661bc485c570dae1a12bca2d4dc38c92370cad955c98c9223ac3264f61807e5c8aa1bc313286d409ea9490269dff451c8a78a8f2ded47465ac9292a5df0c5c977574ba3260a1cba58deeaa2f21043f59517238a474276cc6091fbd48a69d196449daf52e4b0b4db5ab964c4ca8093069b2f)) (q (ReplayFast.packedGroup 6 0x20e441b89bd2286210cba594e710823a1c9f38e051cf2295c42282a31e36308468088470a8e20cc2e495ab265627546f6883f20862ea45688c5123b630ccb308fb9177a291cb11955d29de57d48a8961b1e7e457c8aa8a8f276d539e6f6883f106656ac4228d011086539c151948729161724a2084592d85522e41b94e72e96210c8ed8bbd1bda20fc8218ba92b562b444198b59137a450c74393e71c0a39e47398d01108e151c2e4932b13aa295c52396232aba53bcafa93291e7e457c8c78b6d29be19a43ed942517be31446198aa72ca22abc92d95ff27d22d8470e948b16ea2f045d895e72d4a33749d18e84a9cf37b44198b591086340442385470b922114ba595ab2656275441f866917522b4462891db186626f48a18c1f106e291ca7383191cea295c9738e052c4613fc092812b1cf2557473994ef2bea4ca479f924122521c9c3948fd12dae4c945b68811102e5b0c83394df154e175cb288aaf2bfe40146218d270e621bdca575005a086458480252419bda2ea4ad58ad110662d644de9143148e39d47028e791ce6210c68088470a8e1724422974b2656275441b94e714ae588caae94ef2bea4ca479f831925ce04ac0928c1f107e1f6c208866920862f7c62891db18664fd483d92411022205c41d8aa70fe64c8c55795ff2abe2d848b093cf21ee211418c92e7024a211c334904317be31441498fd10566417c5de959f2b8a099c92d86b104fa55947038fe2a1ef2db45ba90f71882310c9de8ee9252240547c193071cfe579ca8a93bea1ef45848024dedae96476c42182772a8a08a4116883720d7211418c91df25cd56ae42192e9106d5d2e42288331a02211c2a3949b2d56525441b5731a4ae20ca7f5d6032d59476e41988351a02211c2e4854710864cac97488369d0f211415191c8a6572114419929509fe4cac41b4d67908e19fc3938f42a68f1ef42a6854b28c21814b8a4d019a0220da802cbbd22a93a4641e80931f6604e47484d01907a4ba442154f596da5914a7a8d00a1b3436480256d184e65b42b12c0972c49569e423853f2b4d50bea1790dca33718dc8cd50ed908e1ffc29f90ecaadb1a0c33d8e44aa2b310462192912a29381e7038d26a6570c64973525f811e3d82b19d4012c895816b779604ac4f3354b139632a97347fc88e90aa9fdf211c15191c31fde2102897d5012969468e4ea91a314ae291c41b89bd106644bca5c970aa18b4e142e490c52d8542368948d60a25f291c4ea89bd14ae468cb13912ea7df211c38f93ee9cfb26f4419883513a64bec73e50ed908e43b48464f238c3a1e6426a93591e461ebc92f5287a53e4784784549d8656527289bd137250e4caaa20c84728823ad2af0caa7137a291c73a8a99155e20ec41b94b52bfe57847368d432ad93dd642387fb0e3e1f5c3348f42a1db23e484150d9a1b2572ab13c9d5106a335cb1353b7937a4edc4195651ad5a557c66e91772bb236caaf8d1431cea381489a94ef2bea557cb5694012be14edea0493b72ca14cc655389bd1cea20cc4e99331226a43b2ae6d135155d3b1ea908ec6a46f20f4a0a8451246d55f642387d92af9408e41f90232b9936feb9995129b9337246df8f74ae17544cb999644a8135944b998a4728115c1e7a48f7ca5ef34fc6a396d2a7ef200c26f85dd258d51563cc861d2a8213548948f791c9d4316a5f954ca1b33374aec55cdab9a4362aaec9bd27ce20ccaae95e3276f27ac4f493b7096257a2876caaf2bfd3eae4288fab21d958361b383731f995d6ebad960d10a143b613c81ad21d9460ea0a844f24a157ce41e85dd2be53c0e41984051e055c96a8892c2a7934f2460f5667acce44aab50cbbd22c538868dd9394a42720d438192129f6340b4aa05689a8265d82924c83d27a249229a4cfbf0f024d2271ac2a727d54d269a48fbe9ee33a3c13b826e9c7b0a4471e55e19cd62a644de8833155e52d4aeb93132bc14fee33493faa39745a473c4df381260a4c7a04e3d84e209ba82bd0571c7a37caa0fc20d283d4c062118f289eb30a4c82f8f40ada30a3c1335057906a039482b5527937a549c41951a394ae26f441b8a472c4649c26bcc9bd1af220cab27ccdd2c9d49c6523916cac030c64b00540199ba45dcaec5527906a274c97d958ca03f1354aed4d5996da57d4a6f91bd2d5a52d498993069d6b1f5c75a4f0787aa3be28aacbdf2c1255945d49154a7af4b845d856d3906a37d4b698423282a4f5c78356b5a6364faab13d627226145f622785e122f945b64de883322da3cc28bec423093645f28b6d2731cfa5aec6a38ffca77f2ec4b4e918727d24f049df548ba7824efcb088c1f2792522a6cecc271b394efe6128d9d249a4efc8b64f6b9ade3ab29dfcc491f2e4efa680cb59200949369bf916f1f2e30caaf0cffd1cf94f2678d93c89db7447476d4d57a782355c9dc95e123093bce421861d0ff644a488e95531c523e72af5c8470d0a446a83dc8470ffe49029e2c0352789404e8329316a48f44fc73d54a9907a059ca5454099c4e52d283bd0c3108a41dca049635248d41de41e816b2925361e79b8840a48f430c41e8845026240944214d699866210c5de91bd24b64fa470e8bb1178235a2a44d489248d45568de925aa79b4f348aa4d699ad24f0460f96111e36361aa04c845218620f441a8079038204c4a0490769ad3) (ReplayFast.packedGroup 6 0x5d6e41e854727195bc682c93ea9a5f2f0489593e91c3a4f0492a96112d0134c64228319024247fab5fcdf92d7d568eb1e95a2ae4b1274b924d2d9a5a34c469796f128365d6aa80c9bd27ce549498995009ab353348b1512fa37a44bc6ac53b9908a5cc4a2e9460a7934f246105147a28e41969f390649b033604832514fa4b6453c5e68bcf27722f04362974c9abf357cb5b4f2f843e58da8afd25b2cce410c8af4d8b9b16597a81bcba9206d423e380908eacab34fcb2a507388ba101433e90729c1b1684706562fae6220cc7cd962f1e5d584eb09883ea55726f48a193e72b2e57d471d8b592651439e87392aaa45356841409544a8032a9caee9401245154064de93e7154e20ec4199235296a575ca80903d2b1951b6b98861d106651b4a1d96789cab39543248d6b1ed53b6641f87eb1db15016a02952eab1f20d43869752abdf5c1478c4d6f90660f3cad082812b261c3ca40864903ee35bcb815343907e1facaa08eb0a90b1bfca42568f96da577cb4756ef94ae26f4b1193e71b6649cc52b89bd2c464f9c55388332bfe36ccb7795cc9e7f3cfcab7955f179a2f3c9dc93431b654c0641a849b2601355e78f93a6a2c3410c8b05127a24e37d2914c9bd27ae48a4aee5037a06e35146ab5693ae9e1b0cb4953d796da4f5a68ec8330de20a0468e56dfadbe5854af7958ea06f2ea441f93c1206e355e5b68d569b87184c6e1557990663a54abc54a1906e0c7441986f108225cc470b94a1216a17449a6852d1f02432a85ac8330de2385c961940f216958a6ac38df1078658a2a7acb6d137a53d4b0295ca9dbb53348b791f91e2640d48b1967718864a4476e9288ae5f33748bb972ead03458ca169680ae635cc441a88432e96211415892e3107620cc988883d26be521cadc8ebd046e08d4a4b8836a6232114ba588430562525441b535f906e20e442188452e960c641589731106a20cc9af92e910854d7e41e91e122fd487e80d85e1243d4bde6a292f69cdb450c9f38e05262e2a9c73695cd26be5ccc988568f96b25582a77cb5919b159a65ef96692c21457e5d595dca5c720ccb9896a29b9320fc3598dc9252d45169f48e1d22d647e48a28e7a999b2ef4aad5145a99a458c81a4f239e46210ab10d62122622d8c8a24cdb81fe0b2c66d56079996333cb034cc7998e33326c0d1e51b024b8ab3bcc4b2ced45066249140a85b3124a165163989259da859cb63216547e662891f8a2e731448b9500d98a24032aadd55b22c53cfe79f9162a00340048af5161aab6458289ad13529dd578eaf194eeaac35584b474cd9aac22ecaa04d1292155446688c9408ad635ac4419532ba65620f2a2ad45510854fde29c93f6a0af415c41a4fef85623fba75aceb5108d5a36b468846a46f117491b4fb186563ec29fdd3fb108d334e6698cd89ae708ac6b94cd199963342a46cccf291944669f39118a2a34544b0d5025abea4524b0d5731906e5cc4419974b204a21148c688392d56210c1589494a7270934b0557518faa1fcc3e95731a04a210cba5884505625cc441d9751107a20e4a4393932e85419e422884127d63aacb2e574396da210c81288452e960ac4b98883b2ea220f4ba192e502de05c441988390b924cac8c6845d290e419c4de9143151e45a4a5e8ad1154e314441b8a47286a0c64b808ff320d639d452b91a3199608c40eb91b7262e38ec5b192e12cba590c5de95f5283242cc6a893cd183e5a8437f81d7205a291cba58843137a1b8c36f944b2cda14145d58a6b1762599c5e09167248a46145ac8db4ae63210c41b9731106e210c974974b108620e48128845231a0ac4419948722255cc6974883ca153477c8545393a04a210cba59393107a20cc2e4822b04ee5cc49e996c32cc60244890883aa5af477c96b54e58cca5392ac2c83f0fd6561277fc83f10661bc4332845d2b42561a812d02510865d2c41b883d108a0ac4a4a5025a04a20dc421974b108a0ac4a4a5025937a40949f391431c0a2a3c5689149250a57d441988390b923bfc29c883f0822295c628884517525d2c6198843106e291c18c96232c363cfc91f88331072172477f8539107e1044421974b108a0ac4b5387eb290e5b0c99286671c2548fe4208c211e3648fcba58843108a0ac4a43523fa2265b0cb598bdf281a275484a8bbd276e4b9c82191bd297e48fcacc86692dd5384e421974b108a0ac4a438eff0bba20fc419883710720c647f984110b924b9caf68e13297e5662812c8432e9621148128121106d4b6615892d8aacf20fc3f5866f2acd4ede54789bd148e39d454c8837276e20e2b77d6ef20793bfe77f883d2e9620ec0b594fd106d445eb3691df222d3bfe421974b1dfe21141589009106d3bfe41b883f20862ea44de93e714ae404c77f974b1d425dac8a8961b1e7e20ec547816b15a220e442188330b924b94422817126562754af091bd22c241ac6fe831925ce0ac47f98c51082252fc7a38ff12212291c5ac900e9fe33fc44205109906620fc20885c920862ea4b539325221219a43328bdf1ad1442641985c9107e104488490892a8e52acaa14ea190865d2c42282b110760ddc419883f10723a848108319082252547f992e7297e3afcb559545050257b2b09c6052c25403e5b0900f13aa2a9c41d89bd1066588c8b696272a263b5cb85569b94d229acb4d8fdaae97))) (q (q (ReplayFast.packedGroup 6 0x20ecb1c827717be295c1eb970b0c92525497494c72bbe5a3c5ac8dc1213630c49ac916129ea3684a7790532cce210460f93e922ce3e5c9bf56c9ac723c04b2f52c9a5922112b1cd63910725b24842559d908e2114b9891a527fa3582b64c837107e211c3ed975ca68f5cc442393d90cd21f6cb72934727dd5d76b9888470ff62114bae96c8ab775cc430e88332b4256ec72a5639ac7220da68ec2a527d558e64229085106620e441f84110126388ca4a92e9298e21043f596391a3a0a4ca7295ecac732114bac91292a8220fc41c87eb210a024c0948833082248c441d816b2c723d94ace8eff2b0e199c3368e9d264a5664a87946cab0f5cc430e883f0fd620cc42283190822561c96f95992b26566c387802d285e3bb40fb5587ae62187441f87eb10661044ac29587264a35ba842c839106a42149548d31108a0cd4a6388369a6320dc422813125d2211418c9731108e1fec41f86690c3a33e438687db106610448d28d311b8a358481c8e4725ca4c6441d8da12306503c72a8eaf1bea372c86e5137907e20cc7df9136a5534214b848833210a20e441f8411255219b4a7488410fd620dc41a83d72e621e64386883f10663c046e18f6ca55320cc8428839107e53a442087eb284a20dc7b6d4e9108221140988f6d106a0f5cb9887992e3a20cc7808f7b25525504abf5085907242148e5884122a6485c41f8833108e1f6c208951f0d62211441a84510cd21bc474a97312dce1fecb1a883702525c3cbac93fb1e86398c796880f2af213546d690ef26925282abcc83510663ac4abc94692629485e8e58841210a21148c78c3117be20fc8a988470cd220e43ed97310ff630848238a571af220d4b1a89bd10664bec4e993e720862ea48a18a8f22d220dc52381291992485ca63970f1c6a4f7499e833127f640e47a196d11ea64b94a6b8aa71cda55c40d69149276e549ca0c8fed2e1642ccb569027279e4dfc9f48bbd24b5454e42291cb10820a94a338836a26f5c0c89b51cb906e26f48a18a8f22d220cc41a92fb13a64f9c94291cb10722d648a9883f0fd6295c6bc9731208610445d4975928ce4ba4894954125362114a63883f10721fac41984112da61bc433295ecada742144229467298e04a478096d2a537211c7ba929b0ff63c843348ad30a7e152ca9095f522322a9c994955f2a4e409c8a786f12ace58a28a7d731106620d441f929b108e14fc5538f7515a62d6497d89d3175226f48a78d57148e5c2a8a7cbdf107e4ba461890432d3a4fa470e96b727822ef45e051379d5e50bab69c8450422084c13192ad2b35421641c89bd22862a3c8b4883327ce4a148e596a316b22a9c8a99527246a3a0c99490852da620dc523883f208620d4b988b59137a450c547916910664bec4e993e7250a472c8a996a3154e48d452b95271d064ca45d48839226e46f4813884526064214a4a914f108e0a9460f92e918623e5c37191d917be2b4c8a2970b27ae5a72b69c841184220dc4229731106a4c0c1eb870d0f3218743248b5916da58d441f9043106610445d4812925d2525494e8c3122523b844238d6109b613543fd8f210fb619a447092e529ae5484a158cf92bae44bcb698bdf2c064a4c813948126424f3caee940f2d3a55549f492df26fe5d8c8b2514fae621e6441a930325d252548949541186220fc41c87eb1f2e2d645b68a8f137a20cc97d89d327ce5a8c5539235228645a49428a572a4e3a0c8e59153265218743869635208610445d487fb1e4219a48a7955326de5d1467c91bd252650ac6fa9603204e2f7ca4095dd2d3a4fa470e8fa32e6220d4974936f07ae1c34422883302d65174780921f1fcd3e8e9bf8c1f058a1d047d19164a10b421441b4dc3ab32370a842c845107e20e40949085108a20cc41a883f07ae1c34b9887990c3a192441c963508223f043f5816b23b24bdc81b8bdf0de2199422892c51d62407ca4a5037907240dcb9888352c6a20fc7e0816b0fd620cc1eb870d0f32187432493031e1a1fec334947925ee37249dc8d5d1e02487c6b8503795a6291c41f9043177a2a3c4de8833106a4bec4e993e72d462a9c91a973116b2450c8b49285175220e4b1a912f24b6472c8a98a572a4e3a0c994956f27d23874aeb8f972e1653d481b918524aa462c6ce942d1cf6458c81a50859082421494e8846a10b2114b9887fb0cd2469494e9084a3b320fc41c87eb108a0c6441a83d70e1a5cc43cc861d0c9220cc20885c92836113c2f0917d1e2235bca4a92e923b23f1c8948df52e7a50929bfd4cd26fe4502b0ac83308a22114b0a96df2c2e5b1c8cb9724a617211c9859308a76320f42ee88470aa22114b98883327624c244208839062617243ed94ff0e5a47acb6653b18cee19d49ca5247907e1044a0693252b26561271ace35108945068b19141248d4ebe5478aa7246a2db441d88392bfe4a4c9d7574dac2245bc8b9974d1e2544beafa912ea75f57749d793b122ee3e14b27503da7da2112b27d3d72bba593ca8956c9908a0c6442381290cd2502484952c9825254e4a3392c9054e022cb64512b97524f5c5e0912b27d2448c81b96b7ac2245bc8b98e7b2e9b44fc8b1967727924a228a7caa7148e44daaadcb6d29be4a4c8de955b279e45ac8b98e7b227e458ca66914f27d135669f48d59227d5bc6b788844a06f2ea49eb8bc1206d) (ReplayFast.packedGroup 6 0x21046f994530e3e1f643fd8e63108a024c14995bf1f6604e47b8575d906a20e47119731108e1fec420871f0fb25d74a5296391cce19ec9ec93ef0a965184a1591f729c1399e41d88451cce4814ba28129106d5d1642097311c46211c38f87fb0c3a43d43b787992a8220cc41a97451f7e55fc72788392c7252943ec827707ae1c348538211041609b4133822f045235cca0a809921261ab4b2c933924f607f49c1901b0bda176c281907923fa544486b940f1d5a4b0c6ea85611bd64c9aa70c2772e6218743cc94e12ce620da902c845063220dab5ac84519a25894b5a54a5ae621e647118847294a19ec90287fb1072211494f9129223a492cb8c529fa92a20da925c6ff2e621874371924aa94b529494f9639240a211418997310c3a388c42387fb19a209dc04996252ada38a498d86ad24da4fac7ad91ff2972426c7798dd120a60f3c32454a59c46211c94f8835106620e479094a52e624dbca159302a94b58e49028837235b2114b128277292a46b482c529fa40a20dc42282a3253d4816b988e23108e1fecb1c883910821c7c90295a7294a55b2902c8411cce48147338aa71076388c423884110721f6460f8bdf1d223a0c41a9731108e1c7c3fd884510661e649b7954126b24c0c1eb97450a2a41c48c18d7d2cb53a0e6189731108e1c7c7cb87fb0f325504ba28e829d235cc471188470e3e20e43ec87fb2c722114049956d20de424c74893fc9d0720cc7fe8a8f137a4f9c91a914322d24a1452b8b6d258a2eac41c89d32afe549c5698e832bae2d6481294df237a4a4c66693cf26fe4fa4b3393d7106e291cb854e67a5d220da902ce23108e5cc441c87d927de4f64a3086370e3e19ec3fd861d0f325504902575d908e153434090929c4720dc711975d108a399c158923110815d7641b883b02d6211473382bf057a5d74b359639107220cc09494c7246e474c9e88ed32a723eb47448069291a3b7cb1c883b0376211441982110416084cb6380d920fe128cb81530fa61e471493c8d7aa3a75d7441d816b108a04a48e994c7066234b4733912910823ec481688332cd648dcb989639106a1c0c98093732cd620d4419883b02d648dc98a8f01243d4dce8e28df50c2a4dcc93c8845298e0cc409491d304ee08ac780926104de0d9c1478faa9ccf519c41b575daeba20ec42088451cce0ac49184e67a92a20dabaec83710722104b35816b2eba44a442282b102520c648ff8e67299e20cc91b82bf057a58e4aa092311efe504ca86815302a2400c77196bf0dfe5cc430e83cf1fd2572478e924923e15afeb5f925f24cd5436422975d0562210491881292e620c648ff91292a8259aca42883902d6399c4199237057e0af437f861d2c72504ca8697310fea2004a4286ff0c3a20cc6b283cf1caa512431b95c9080a196c9048df10dea3c7426d8853249236c2a86d6bf037654349e88f1d272e41cc6f89735285647dc1ec8f1704ee4ab40fe8fad1fee01a46854f7f908a0ac48949731290a1bfc30e883921e2136c9cb8fe92cb1499e7548fac9fd31bfcb98861d1066359472a8405285541ce4229731106641cc7f4841f2bb55afe37f97310c3a2114419883526020f5caed8df52b6e136cb6396bf2e69399e41992372e62503c2e48e6720f220d480d948507ae499cabd920b08523dfabaed495106d59ae42296392cbe026404b8fad292a20da962d2c52cd620e441b88470fb65d72b35c8452cd604a441b566bacd6211467c8129106d33e64228837063220e442087eb258a33e433288330de21044b1c97311ea654e496c90a7215640b4b059129057a0afc7d6954123fa090c12793d11c6252c4a4690c91eca3abc41d8ee32b42200c26f93ff28213d4e4228837063220e442087eb258a33e433288330de21044b98861d0dfe47fc85390ab25ce582c89482bd057e47f49e894b127b63abc873940f0b923d4c9fd4ed3a81e172473353fba46220ea962ccf910724b1441b88351066211c3ed97310ff621142288129298e4ba48d2902d27f635847698815101e4b949a388411d8e58ec70b940f264158eeb98963b10654b164198cf90cca2114378883508a220e42089731106e0c64094966b10824b1496c94cf1f1a40b4b05912923fa5c74aa096470d663abc7df93152b424174a34566bacd62112962c8331072104467c86f1106a211441b812906325cc433291ff258a21043f590a72156582c8949096a58b5cc430e883308a20f3496295c899f358e441c88452c4a33e48c68cd101264c6cace4cf9906e33e4ba39639106e33e4b708bbd208e26f44e98833106a4bec9f39143151e45a4b9888392d92211c3ed884502520c64a0493fb1ac2535c8a492852bea291c71387fb20722a9c73e95d72832410c52b970b216640046e056e1908a04a4b12827727d6416401680992dc242f41028f409b832ef4823973117be410c4208c1f1f2e4f3c9748c3126fe4fa492d8d2b16b23c7a67cd731106a20dcb6488470ff620e442281290632502481c883b1ac24b9433487db1e8658e4b1288330822187438691ff19f2370498c92512d96460ca0780992aa63954b7894f29b835cc441a88372d92211c3fd86690c3a33e44de89d310664bec5478a471c4e20e43ed884502520c64a0493fb1ac2535c81c8aa71cfa575c8a1916927ce4a14afa8b6d227647fc38691492832)) (q (ReplayFast.packedGroup 6 0x455e9aa9697a0ee20f440d8547108619ec8e1832b1fe620da9aac84526aa20fc143969704da1c3c83b883d21863dcc41a85e107ae3914a0680850102455c3cc8fa7108e3eb4a43958f2b6e20dc01a9389292d3e9e83b883d106a0f5c2f08fa70f32205c4088d4d106e40ac420871f1c82554ab4bd3550dc641dc41e9355103620fc8ab86ff0c3a41dc41e90c30f32191c1ec884728d6464c03d883722725c8c0eb8fad292d4d56422883f20ee4d544239697243620fc9aa94daad2f5a5c9538e4499ff20f467f956aa5fb44440d79548a43720fc8ab9355108247de83b883d1e3a47dc2a28837227247f471e51f7908e0a1c41b80352272410418c81d7106e41dc41e90c31e3a51aca42939700f6464c8fb91df26f2486c97e92689c7b52148e69714a6ab20fc9aa902b106d4d5641f93551c7a41dc41e854722ae210438f87d9212138f683b9697057e38f29aad355107e077c89c8836a6ab41dc41e854722ae4d544205157908a20fc8ab88431a9a456c87088369c7b3e1c0eb9139106d353683b883d103639140408d4d106d455e4229157108e210c41f9077056238f4b4bc83d1c8a4634a43969699cb4d3c99f8ce49dbb3b74a668c41249a5a0271ed077107a210c41f9157108e0ac4a438f3d2aa255aca9b91d106ce0dac41a807b264638f499b8851279620da672c06119c94386870935aa2af455c41f81df108a44e441b538386324e0c41b803520ee20f42f08287209657ec86691b319ee338c8ef9548a2af41dc41e8547108620fc4229157056220dc89c8fb903ae5d94835902f26c9353689c90e183ae41aa8abc83f108a21043ec9077107a151c421909122521ca439388372272075c01a9077107a41ac7dc948722ae46cc87052eba67e3392a51c3d729455d5e38786ff1ae93ac641f8eaf0da63ac4bab840f25d541de83b8d4d0f325c5c26f8837108a3b84a4a5077ae2e210491892e9106d353641b92e910855c5eb8b88371a9a41dca658841108a20ec0b581ab010e04a4a7d94cf28ce341c41f8319006a09fc0d58087227207dc7d2820319ee53946ba86f12299519e41a94672d0541de6a68837108a04a494e883b1a9a05ac41b81ab108a021c09481a7037a41dc97494c7292a4d9c68395e5057e348c885833b1cba392a6a6c8471a9a20fcb8b85472ada35848949495106d49f68cf8e711be155b642192e9106d3536b8b8d4d108e021cab6906f108240ac41b4d4d90864ba441b5717907621140439717106d5836b0688469a3b34744225707a4b65c1c8af51d1908a0c3c191909ca8d720d4234946a9f2b33dc67252398e060f5c3cc861d2856194aa44d489247148469088df09dab1ca476a4d43907e35246a18f9522ee2ea4b4e91d12bb9519ea0d8845050e06ac01a9467299e353401a927d04125b1a6a6cfad00be3534b7d8e8c9e171e649ef8f0aa2071bfc421879910764874a11910309be5c6ca159395084a54148935581ab0214847219582a7ab504c72752b78ad250bab7dd6fb01754d86420836d26c24adc9ea5451954e514441d8a571b7e4cb2b27d5dd22ee593aaeaca5728a25c2a735ce6b2bfd5aee52395cca8a3295cb57958d28a25aea735ce6b24e65752892d5eb2249592e41a87072c95388678e8e20aac349ac7cc572f9a565cbcab05433abba5cbc6ab5077908a41dc41d90c3286620da9ecc8470ce2583c9ec96f2a0ef41dc423853f233a20fc4228131286e4eec83d5437a0ee211c29f919d107e21140988841062650dc4218e9b1ac149d6821969ca33b2114861919d107650cc41b519da33a49d404388452dca210c19690772486483c117961ea33b210442296e5286e210a93ad6e5108649d441a8845026241dc42390c3010e467441b943320a24d1441d8841203619ec38187ff085a43b43739104a1db211c33d90ecadcb49d441a8845026241dc42390c32dca524cb7293ed29ee2102a49c087292652a48ce816924863664997822f0e1e37dc3fd8f1508523b1484987d9108221149a591c8a7db5b9442290c303be0c4c9c8884502624fb4b8856e5a4ea58d441a561fa252569a735c9d31cd6587c41a54f7a0ee211c3ec867b108a4fbca7b96e4a7df4fbc423560f908e19c4b075275a18649d441b53ef8fb24fbaad3c8470ffe569ab79c54d2de558e6b1c97311c46211c8b4883310724e84a5293d91d8952968b4973109be529471188392c7255f442096e726b2211ab1cd169294a58e44198df32d4545a641b94a5137a450c547916927ce4a1471188472c4a20e4b98970f2e32206c56995f5154e48d441d975d2592549caeb914928325d6461094a51076388cb9888392c4a5d74423970f2e32206c964883515a62114b738c31258a2eacb1c8b592a16557c7e496152a263c7c6ab8ccd2cce459c9bf96391066589441a845110725d740ef884506261274961537fadba3fd49bf8e57177a2f02961c2770da6546c96157599066529441d8e232e6220e4b12975d108e5c3cb8c881b259220d4381845126022114bac94c702525b9cb1c81df06261fec3ec95411cc63b1c7df8df5255e20cca078f6520f25054adf52af84164abab12c8452eba0c4ca5296392c4a3d6c09c8137263641647479019283e42727adc84504ee4fac7ad903d05524f747a082032a0d56fe80d9314aebb58e4a52883b2eba5cc441c8e23108e) (ReplayFast.packedGroup 6 0x558483551e7a0d6479cb3f8069203642848608d051d31573e18c9077107a210498f803504fe44e482095c70daa1b940fb91fd20d6573ca388ce91f223a8c6c45463a0ee20f486185471036210c9aa86712386521ca3196ab137e4f9c52b9065209e21045478ad1250a40945b68b592bea537cb968ba9205e441c41b89d5106a4b4488c91bd2526458478d8c21063200d43ed8c3320865b1442093552e5a5982b62d4bb04fe5b14b3f966f148e172c73085e320662a9c76f958d2baa50bca1986b50d621accb4e95bd2e9e5ca486c9167231245ac8065661a0ee20f4a068319263e19c42a3881b238640bc41a80350fb649bcb30909523a20ca4b0591fd03b246bc835918125463e6493583691dbe0a048ca86cf266e50bca388fbd2cf9413e83b883d0a8e206c9aa8671209e446cb9b9355209e20dcb96940eae6f20d4b9b917908523c3aa07d077107a206c2a3867122363b549bc94bb0b961714a0787db21060c6401a96ab278e1fe413f91f5206647f476f9519285e1e4c34c869d2c924e74aa55569a2d64032827d077107a4d5433885471086206c8e188370fb649bc8279077107a55a4b9693550ce2151c421881b238620dc619919aa09f3fccb30904f2cd9466e60f9077107a172c2e2940f148e466c8618a572d5626fc338881b0a8e40bc88389d5106a00d43ed8ff3290e59b48fe8e2b20ee20f42e585c5281e2ea45ac966515a24b4486196ab137e295c83291352bea4ca48218b6d29be57c4813803527ce19c43ed881b0bba178c553827f2b9a40ccaff8edf252652b486e86eb0d6a1accb498d272b7a5914aee95cb2d3a461c986900c9c5738ac8c8940d08de4de493e8d55233e5b0426486b50ff243ec6ed9518aad34d5483b883d0ce2151c421881b238620dc18c87db24de3fcc973966d0256413c9aa867120ee20f42a388431036470c41b902f106a466ca5d937909923fccb3691fd0652474423791e3226611c4ab485110a26518cb6087f9233e5d4469a86ff063200d43ed926f2e5a39c487d8ddb1d6e5464af68f6f1c1e3b7c35c86991d5e3d5c3248dff0cc6525c0fb8d13050a397c888937aa09f076416691af2301403672b94cd22c64034789904f188a4a247048bbd23095cb6422972d20ee20f4b4b8837205600d4b638841043e3c7469b88352a92151491c5549906e00d469b883520ee20f4aa496b3050e4d54b96935b049e1784899940f218e3ed41269697205654748c9884720c250c440c881308d24bbc38196d902e233b4b068fcd06ea47a2aa4d72d106e00d4b639077107a0c6427f820b214d418683b883d106a11a42f088411e3a1fac8fe8319006a530487191ab23ce172c8309549269a3804ac587031e3239046f25193906e40ac420969720ee514c41e4d37ae5a20dc9aa935b049e09340eb969720ee20f496590d11a6e211c8c991af27e534de41e881b28415a5e9aa88432d2e34dc41b5697ad2e5cb64229077107a430cb96946b26aa5cb49cd94db108246ec83b883d1e3a1fac4238837063200d48c98cff22520af415f8fad270237dcb9193912d8e37c41ec91fd049e102471f93db21a2534c3cc86ff0c3a387cadb948124fd33fe67f883726aa41dc41e9431049a4d6a67fc837063241dc41e972d0f3200d41438cff2736211cb96883726aa41dc41e91932a7e0c641439077107a503422e969f19a64d82a9fd53f049e44e2a9fd0d12a7e47dc6c34cff906a1784234956b07ae33fca60920b2a4613fc2a28ee72b5e4d3c8d590e525d54e6e41b83192e5a00d4143935520ee20f42a3881b2d561f6c338960f27365084a0796ff26aa41dc41e90d1049e4d6ab7fc8350bc233fc817952323ce37e47d690e52dfd5cb64228843106e4d54b968d369b13503422e90be9a6f211c1589551049a4d6ab96c837006a5cb49aa867120ee20f4b55881b0a8e20dc18c8035050e34dc83b883d0a8e206c9aa8671238640bc41a88372326438269bcd371daa4de4a5d940f1b1220d42f0952323ce4d6c872933f049e3382b96d3411081362683b883d103652ec9aa90d1049e4d6aa10c83d0a8e35dcb075355a6aa2112735caa71cd54d569aa883f284220dc01a935b2d8e075c41b8cc72d0a452aa10d077107a508441a9355106e20fc01a96c7043e362481588411e3a5cb42a29238ae5b41dc41e883f26aa20dc01a96c706325cb427f820b214d5cb641f9355106e00d4b639077107a508441a85e1050e3624b9688471c2a4bf4409958b0e0611a410f902b10823c7489996b32db237e491c51e9906e00d4b63821b06320a1c8f493c520ea03b46888d0f1a1a3e948588d031fa55b66a079077107a430c41a85e1106e00d4b63821f26b6075c8fe902b10820c6414391df22965b649a7902d1c024394ac08e411e521854879869d2ec14bf683b883d107e4d5441b9421106a00d4b6383192ad613fc10590a69c2b4d5441f80352d8e082c7f95421907e4d5441b935b006a5b1c83b883d050e3624b96951d03ae211c41b92cb235e58348c98fad23be086c10c92ef006a50849f983311c2a091412592fcae5b20fc2a3881b28a619ec42081df06265cb48df90fe9b134d54421832b107e4ac46c4915725ad36266c488351a9a555c7c34d4da0ee20f479e8d4d2eb645e441b8fef006a4d6c9d69382a5af210c423883f26aa4ac48ad92d7106d)))) (q (q (q (ReplayFast.packedGroup 6 0x474429c92e7270a46e42ee91332226049401a883520663b7c7298841289a4e047de8cf7203a037c07095029ca74d5441d9077107a430c41a8845108620dc18c904f21c64b9c9c28ce5107e206c42382b1213a3e3c8fe902d0bba14e489985c51032204c3f594d11076177490e8e531d5d438e41d8835108a41dc41e8837063200d42ee85392be646ac871944f267e4d3c13f807b1f2933964229077107a20dc18c803519ca206c97390e1025601d474982b1108d3a4e4228837063220f429c94871f72444c8dc8e9299cb0a1c83b883d106e00d42ee85392be646ac871944f19ca511a827d355209e41dc41e883b10863da4332921d108a41dc41e88d108e214e47f78837063200d413f91390daa1b9474681f723fa48347f9902d28e1413e41d883f10863a364229077107a234423885391fde20dc01a845d281a521c87091b91d194d564229355209e3d5413f95c1106e00d418c81f71fca41dc41e88470a8e5a148468ff29fcb4d548278f552b82211c7b9883520ee20f486183d70f3209fc2f08837063200d40fb85471fca09b438795b72ea647ac6b055c1a09e3d547f2827f20ee20f4861826d04ca3dcc3878081010a20d47d685e1290e20dc01a83192e723fcc0fb968507ae56dcba9523d97824f049154fe584fe41dc41e940d04c93d56421904f04fe3d5441b831923823f941324f55a0ee20f4421904f04fe430c7aa923d04ca3dcc7f28835290e17841eb8837006a0c640fb94032b825d4a91ed04f04fe41dc41e940d04c9441e423902b220e11d491e510796b241dc41e966515a2430c52b89d523ca404cafa932920562ea4ab78b6d29be30cc5ef89bf220e594492d93e91c3a5d349e093af1781413e82788449c7f458c81a8e7aa09f41dc9aa904f1c7e1994af796cf106a4d4c4238837006a332484a960b03b209fca2b820323a94d4e41e91a108d219942a3881b0fb653049a956cfad2238faaf7d04f26aa57bcb488e3eabdf210441b8319237620d2735d077107a430c52b8a4713a65abc8f2883715a239aa8ddd077107a46848dd91e320ee20f48d0870308d2430c78e87990c3a46eca1583d72bde09fcb67560fa65257d491890129c7f413c83b883d218651ac82793551c7e583c423956b2e5a20dc37f861d0cca0a947a38313213a3474b058eab03b2525c81d8f571e2e3b7c36695eca45748ac9d491f91cf640d48b19677188251fc944556b906e4d54b0788471c7e0a9437f904f0c3a1e64b96956b1bfa18dc77b807b0ca20f64b91903aaad741dc41e904f290a534c5de8a47106e41dc41e90c314ae4d54b0788471c7e0a94ab589d51b02479437f904f0c3a19948218def18424b441898b6d2e5a2ea45ac8ad12aa23fcc68e91e12c1604aca9b8a8f03b20b1c8d88e65235e26fc94290251f16525c620926d186257d4ab79293237a4964af491771a8652cc8988bc122ce572cab4503ba35e1bfc30e86651e8e3fcca4b91b11eae49649368edf20764654af65119ad5e446494991769bdf20dc9aa904f2c1e211c8fa8e3eaebf1994b05909ca3eb00d48dd9077107a3c74a42827f1be237e4152944d292d35eeadc8d7a9c7f20dc9aa904f108246ec83b883d1e3a583c423972d0cca521437f8df11bf2102471f831910821fac8fa82812bda427415e914a9c9f21048dd9077107a3c7433294850dfe09fc6f884091c7e47d630e8319006a21043f5879923ea07dca1791fd29021a7475784d527b64f7c727560fa09e4d5483b883d04fe20dc01a960f20ee20f482794531081583e40d85472c1e0a9433887db290a5d7c9a991a51f7251346fc8eab1bdd413e82788449f1741dc41e90c314ae441c41a92d113aa2b445479118a09f210c827832b1f16211c1588837063242727c5d3551f16413aa32c83d1036151ca324f8ba0ee20f433288431036151c8e1832b1fe620da827d04f1089540ea818f8aa09f20dc18c8843209e5cb49aa9077107a430c8ad88350bc211a4a91964b108e0ac441e85e10cca55ac7a3909d290e40b4b0594a32d7a47f435994eaaad720f4a43956aa2b720dc18c8843209e211c15893550cca456c835909d1d7e0764b054ebf9d7e210c8278847056220dc18c909d26aa3d1cb9688410cca59b48fe92bd205a0c6401a827f00f61b4c37181f72bda51c476f92651d6242fc701938e9d7f20dc82788431d7e40fa8bbd5dd286633748bb4d43a5262ea46a1969d2bba50cc66e8eba9d7f571c8b7503fa6aa21043f58c1f148e199482192d1106e210c827884705622db4619972d17522d6483b883d2186295c568827f264601ec820826f207e2ef475f92a1205e0a4495e9435151e27544df92932dee479489a8e27204a44bcab7925b22ce3a8c8b591f91e2640d48b194cd1cae2f04aee943322ef45dc75d4ea380f6310462182f51d463d3c0d881af1fc545be42382b122b6525a76ed25b27d2533476e916f178247e4aee8f1319aa3d2481a92d322c5413e83b883d26aa20dc8278841006a151c421881b0ce2470c8178fb9106a518c12f944d2701518e83b883d26aa19c42a388431036470c8178835290e413c42093eb2d5620dca3187db21060c6401a926f23ce20dc83b883d2d56151c9aa881b209e19c442191c3205e20d4a43884119e2573c77d4cf1806a09fcae38cf120d5479e13f95c723ce44e4ae386d523fa) (ReplayFast.packedGroup 6 0x20fc821803506262ef476e92cb108e1a0c83b883d0a8e55649fc93f51086504c8f5906b19de33d46758fb52976422c883901b214206c48018d052149395eaf58c21249a20dc9a0883f20862ea45b68bbd2596211c83b883d0a8e2114b328b592186295c568881b2d56526c7db89bf108630cc9f38f1b148e404cb1195f52652537cab7965124b6459c8b591731cf644fc8b194cd1cae2f04817883513aa2a3c9689118abd7493441b9341107e410c5de8edd2596211c3419077107a41bc4218c332bd6571c6798837249a4d04af58edd2596211c3419077107a41bc6198843107e410c5d48bbd16b241dc41e966515a2430c52b89d523ca404cafa93292ade2db4a6f8845107620d49918035239e2f7c96593e3148e5abcb28925b27d2448cb5b93c1275e2f02679ccf320d557ae41f8edd2596211c3419077107a151c422881b2bd6503c76a883522f248429a0c03526822112aadcb59108630cc78d955aa49b3b7496588470d06211483b883d218621048378843106e0c6492685dd2b4e44a413f913925ce3ee4a4394031a2a04ac8ef92011d1e37e467597571f6a20fc75a96c325fe356c8eb524d906e3b7496588470d0641dc41e884120de30cc4218bbd0a8e211492696f920ee20f49658847108a3b74341906f10864d6c68a822d20d55be641f904323425be489c90411a2a3934805823d225a33ce76e8ceb19e609fc5ef8ba9154e20ec42283192596211c5ac9077107a430c56892e71aea4e148bf89bf217e4f9c8328a8f018a404c812923513a639ac523956f225e514489556f9908e20f440d91792df149365b68b5920ee2b4441e90c314ae27548f290132bea537cb329329106a211441b8edd2596211c341884120de30cc4218c1f177a493476e92cb108e1a0c83b883d20de210c8408cd1045a41aa926c83f1752410ca07956f17be4f3c52396af2ca2496c9f496b7299a4f049268bc122e639ec89f91631882310c774929105ea36cc98395fca1034b2c42387d91dba1a0c83b883d0a8e211440d95eb21021ca49bc906326b6090486852cb9dba20dca7688412596211441b83192d223b74a3b884322f646ec76e9691106e211401a883f046608c4b63820b229545ee4229357063200d413f8237046a48040fb914b040635d2965c845106e5a4441a92cb26ae45eab08d55f2526496caee93e917825842b48cedd20ee20f48619691106e08d411b822b108a09fc01a831922724104b0094ed26ae452c0fb8e4d240234840f48d751cb234a4885523da7d248f2b0dcb6d2c364564afa8cdd2bb2578a889d1131079445e41b8845048608cc1189116a227521c8895691ad223b7441b884129db211415294bf27d55a46b48883729da413c42291f51c9d5a4642188372c023b72b7bd6f7154e20ec5ac9013246a40948979690a86750ccb2797331e6158ceaee9633274d58469e09610ac0358044225691a04e496c8715355a2ce2f0496dd16b1cae4b6aa76c22b1db95a769d3969ca09f3b74115883e9dbb3b7413f904f29da20d49aa9691108a3b748279077107a4d5441d939f108e20dc18c9695108a413c1958edd04fe4d549cf884729da20d49588d4cad2b20fc3ed969522524702b48d63510854e7e13f94ed106a58d49cf4edd9dba4d54b48963510694d5e42282bf1f715a46b48904e9dbb413c4229077107a4d5441d853910860cac76e884710364d5ca4f9077107a3b749aa883b28ca41dc41e8edd108e206c4219355107620dc29c902b19ca44944205465ae9220faa4fc835293e519477291c29dbb413c4219477106d5a76b4e93e91c3a3b749e48d2ea09f41dc41e90c3209e1e649aa883b24aa210479c935524aa41dc41e883b209e507429c8fb710822114152948720ee4d5441d883d218617748278539283a20dc92a91a722661e646b18841108a00d418984df23e53ce679c88372b8e3e1c42387db1ee63fe441a84272e0a538c76296fc9f0f21147c382a51f713ce6420883f205620da8f9d1f30cca3ce47578567256d52263cc883b09be177429c8f392912423e40c908ea34f210441b8035050e469aa0ec837006a49544208845268220fa92ac84520ee20f4861904f0f324d5441d85391e3a4954a0e9077107a430c9aa883b209e49549ba8e20a83b09fc7b98265106e20d4040808506325074a7191e11f5a4c2a92ad04f26aa49547b9883f209e41dc41e90c3108a4d54abe5255ac6a20d2b08ce1d2c22495471f557d907655f478e879909be177429c91f32206521437f94230c3a200c9ef93971be250ac6b291dd258d438e9e793e9281b45ac96dd4cd1c7f47e471f504fa0ee4d5441e8843209e4b6c7b9827f10760994a0692249ab3356473d52dba0ee20f49aa883b08d24b6c6729224a5b7211483b883d21864d5441d883706320f5c2ee8539107e4b6c871884105464e3440d88131032427498f91e1108e3e3c2908fd7226647f4a1585c52756528c6f1840f245a415475c94d0a71b20ec83b883d106e0c6423485dd0a724e348d5944f1b224d9c66d8f8ea1c720ec41f92db07ae211441e85dd0a721fac871881b102620649738847270a0ac4899909d0b8a40b42908fd728564eaca518de31f1e103c82a962aa1c720f42348539289e4b9a827c8351ee609fc421884520ee20f49aa883b106e0c6482790e31036211c158909d0652)) (q (ReplayFast.packedGroup 6 0x5cc48e288451bea58dc30a821f03fa093483e96891f994a1e42082a5250e570a6c5c837282e2114752963f0632362c9c28211214d362ea0b88371d4a2114b2f8f01107a5cc4ba3918d1066505441a85e10b9258d497d8a571af2274c5de8d8b17be26f4832947718624f9c8a195b91e125b0c79b8aa7262e38ec60f96bb2bea57fca0c94551fc35cc441988350bc24c547a68f7d2ade4f3c8b591f91cf640d48b194cd27d2496c5ac955ea7b718149ed4ea59d4a20dca0b9699908a4d5c11582772d320af47f08ff29d4b3a9441b94172e6220d4b1a870310661144a3b88450b92206c40988190bc2435498a8e41242a5acc419883508a25cc441b94170e06204c40c85e11c824c54a3b884506324e142da85af28de47bc8538f632c9a3ec4abd861b1bea5ba428586030fea3f2c90c972b0d3a43cc96056b3ad66104489e86651c2e445c3f591292d8e087cb1b954127b61e443448e0d25815aceb1c8837282e5cc441a9635106656e440d90d528ee515441b8833106a1144a0b9747148e2114b98963510364354b59854517563de489a92151e3a178498a8819102651dcb7494130fea1d146ef9714a8275cc441a9635106656e42288703102620642f08e41262a37d4b7494130fea377ca69860321f608ac7e75135ac7220dca0b97472e6220d4b1a883325f6274c4de8a5720ca291c89a88451036485486a8f1d08a21c0c40988190bc2390498a85c91af24f9c8a18ad12ac65acc71d95f526622a9c2a294191ef25cac82384cb1bea371c91c504790664bec4de8837282e5d1c52b9065226a57d442297312c6a485460f8f9728ee30c418c904721325cac3f085630aba47f45478abd2a662ef493884a125825c2cba7879121665884aa096ad199a5774b838f7d26a93a96b1c883ca1e737748794ddf906a1784b98883327160f449608ddf1d493de64de8837282e5d1c9f391431066172441a84512ac62b4471d92fb13a6295c83291352bea4cc4a0c96b30a8a2a9cb9896352b72211440d9215183e43547cb85e1262a35e4a3b8c31208e44a48e697391ef24a0c5ac8f7d177a2a3c7e48f3f24e25c2c78f5215854a4852695c83f0fd6505c4198df51d5e5094304823929b9493ea0b924f18622d6441f90431752355c93a9167177a2f02b4cc22b2d313c7e5de8b592e623c7c695915f22ce2f04aee8bab0cca3eea86ac84510820a941898d1d03be0db486a8cfd20cd5ba6b749730a82f505cb1c883ca82f5cc442387fb1066151ca0b93ef2c723d629f7c84127de41bc3ec8d67045e1a0413b82652a8a506cb268834acab20cc6a296549eb33d6441a8847106617242a3844f259e211418997310ff6418c69992950bc2204430d8f770e5a52748f794f921e258ec28592189eb358e442388332d56505c6688f59199220daa0bc8470a8e20cc2e48bbd2e621fec4229047137a20fc5d490431c663dd46b09417281a205c4088841184244a4397872d17be5c248c791a5106a2754a439325052658e49f38c312d862b4480995f5106e4aacab793cf285e35046a28f4d22d645cc73d913f22c653349f4925b2d5a291cb778b591f9150be41f9043175258e456892ab2ade4f3c4228125137a4f9c80995f51066104442387db0cd25cc45ac942f2e06291cb8696ef22d6557c8b9925b1ab150be4228313107e20cca178eaf2b420a04ac9944d20bd5036b9888470ff620cc41f86690fb650342e485471e8644a4a43963925295036b1c883ca523210460f92912819438eb3390e2a42b4854095965c9a2f345c41e513194ae2b445239130a09b071c8265167a2ce4b6a706c7f51c19445e18c9117213a4e4ca18565d99925972b4ecf1f2d394b2ea5f929ca8672a9c5b692352bfe4a4ca194edd9dba4b2c42386832cca4d6ca4d8845062641dc41e88470a8e430c8c788431f6e35843fd8f89225251bc396872f106a500c2f094431e324e2cb1e92831ada4a32a4dc8452cca3b7496588470d0641dc41e884120de210c1958547106e00d418c8ff329360ad4159920104fe099c10381f6a6b720fc9ad902b106d4d6e41f88451dba4b2c423868320ee20f4420906f108620dc9ad881b198d4d6e76e88452cca4d6c68a92cb108e1a0c83b883d20de210c1958547238608b48544cc7998e4382b32cbbd1dba4b2c423868320ee20f42a388452cca430c52b8ad1249a0c4c41b9341107e2ea43ed95eb0bba1ffcba4907b25fe4cf45ef948727d609fcae3913920824c7c09291df240237e467597571f6a524478495d91ab63ad47628c21148e4afc73b89bf2eda4194b118a8f2bc6586c6af95f52ab557aeaf5870d20ee20f486183d70bc220dc01a88451cae493413f91d52b8e4d0441f904306262ef476e92cb108e1a0c2a3931f19e635843fd861d2b6e47ac9458e3699e7210c6198cf2a57f11d495f4d5b87aa356c9f055eb9cae20d403d8837006a2114926827f23aa571c5ef95eb18424d0441f904317520c4c5de8edd2596211c3419077107a151c861931f2eae556440b881123ca35849bb861d234a1acc35886b50d6e52048ef8df51bf25ae47838ec4a3cb2d6483b883d2cca2b4486189d523ca404cafa93292ade4f3c553883b2596210c6198f1b22d645cc73d913f22c653349f4925b225e2a3c91a55599cae20d4422807b04fe099c14b8837208244e492695c72682) (ReplayFast.packedGroup 6 0x3c749cb8fe92e425c9cb9a917529a63864aed850d0a2a44ca923cbbd17815c8642288332e4254a2a0bd4172c7220f2a0bd417108a20cc923884124ae55349658836a4af20cc2e49257108a505cb4c883f248e210415296391b1e3d14b1888350626104484a883726ae4b2ca9581d9296e581a923c833108a505cb4c92572e623c74923883f0fd610442e497090d6e20dc18c9357271654ac14982bd046a427495e94dca48f55342278239106a0a4c92357099066495c5ac89bd107e2114a0b96992e12295c8a3963915a239cc9f38d8f2e623c34208904317522f7c2e4914320c64b9429c883b154e565cafa9329106e0c64a3b9357186240c4149952b209a333c6fe8ccb057a08d4ad793f3213a443caa296b11b2e53045de83251a4a09cc1e1969b1f0a2754ab795d31a56291c26a96ef2c8a5494b4e5031a4ae20fc3f597311e3a20cc20888450b92363c41a8d9f20625304a3791ef1d3a5504a129136a4af2114a0b96991066363c92b8f33231a58fc41a9031270a20dc18c8211214d5a66b4c88332e8e102c7009417108a20fc35b86f10cca42e4a8f96531f5254447e291fd10820a9471c5699ae8e20cc22e9417106e5a649095747937a20dca0b974727ce450c4198d8f242a58e4af98ad11c76404cafa8b592652172441f8411227a211468b884128b20a946108aa72e62508422e86f12b423d348218ba906323fcc8f08f5f206235249899273106a27545de95f72ade5aeca5a955f249e2a3c8984d179066363c90a96392be620ec68b85450b92117441f8e17106e104489e90b90cca1bc442283192ace1fac8a695af23c63bfca84951b2982405c701821704ba406cae89056a42b363c4199215106611749aa86f10b921044ad08837227a505c4229731299e532ca4a884122525b1c7d88f2ea42b57cc41d9417106611742e48d8f26aa1bc420895a1106e44f442297312842345c90a90d50a8a5b1c10f963727b65304b4c8834a7b71facb988833239a4f6cad7535597564d54b1c8845106e0c649c2946f282e4a7442089bd2e8e295c60f91ef28ee4f9c4198d8f22862b44af98e3b202657d45ac950b26525a6441a883325f62a9cb9894531f2e291c46c8c3108ba26f44e98d9f2af64cc4b6e85012abe29ac8139645177a355a9aac8372c72363c419845d282e40c4b4c88349aaf496c6ab93549b1f363cb1c883c9b1f20dca0b883326ae363c752954d089e08d4a9588349d4b3a94a0b88371b1e3b3441f96391a7e351cb988d4527ee20ec422935710661724205831929da3a94a0b88371b1e3b3441f86b7108a4d5c41985c908160c64b9887eb1e3a4e2ca958293057a08d4bb392bd1fe553b642082a5212a53b47a28f4729e254ac0ec960704025422a78c8330b92102c41a94f127154af68fe95090402436a9c5c83f1a8e34fc6a28833106a126c89b938b1d393b364199257231a58fc38793009b1f3a9446888330b92102c6c75213906620d42f092129b1f5cc436986db0dbe3b046c78d831d993a967528837282e58e441e8833108a4af4420929d218a20ec1528f45212a172441f841129da3d1ca1391710b4e390c6d19576a84f509c4198ea5106e505cba39639107a211495e884129da55345ef8ad1137a4f9c94e90c5202657d48a18e3b054a3d1484a8c210b9251dc6189357107e10445d4831916b24ca47f0952b03b252dcb034fe195a226f49f38a57202657d4553883d106620d44e98d7925f645fcb5d8bbd2bfe3f82a5bc2012a11509e7528837282e58e441e8833108a4af4420929d218a20ec84a883f0de2199486fc845054a20cc41f841129da3d1caf64f5f907e199441986f1082221147578f5f21bd4af64198ea5106e505cb1c883d0b924d5c41f84112e623c7495e94271b3e54ac6fe8235264a52daa13c837282e51dc4228319284e4874a3791ef2a8148767528837282e5d1cb1c8833107e20f4a13921d09965cc495e87eb0b92104442283192cae375c894872121565ce4a5f96b11fba40446a59362acaf3a9441b94172e8e58e456889bd27ce295c419883f107a509cb2b90132bea49cc90e973109aa4af45ef914716b239cca3b960f1862410c5d48845106a35e48d0917f2b7236ccaaf902725220a94a7694d52b454a4656889bd27ce20cc41e9657202657d4aaf9043183e4f3c94893e9177a496aa5bd54525be5682a95c8452a5652dca5f94749b3f20cc41a844f1b3d5496b98955f2a4a443c30e93d49baf51dc4229357063255047d89739214e0af4a5f952aab475ce4ad154279d4a4af441b9639106620f4b988f1d107e1fac2088845063237d4b1b8eaf1a56509410f8ed9052619ac3338e9d050220d48f1932507a207dc3219426a57b20fc3f58833106e505cb1c883d0b9251dc208884506325cc446886f10cca385ca8f881310323bfc8a695a1257a3e6c6eb86b509aa5424b5c821f1cde1674811879126861ccc7054ea5908a20dc18c94172e6220cc752918d2cbe20d478094152c6a20f42e485e1250e20dca0b88451d4a4634419965f282a20d4780883d0bc24c54a3b83192e623c748e28d8b175651549c284fd28de47bc7d78e9d2a2e5504a6195b51bd258dc28587f510023774ba054559066362c5d59731106e505c4228ea5231a597ca0a88351e0220f42f093150b9258d413b822b28ee0c64adc8f0928aa))) (q (q (ReplayFast.packedGroup 6 0x187476d518d908a5cc441985c9231a211c3fd85471e4210447ba86690fb638cc6b08841267a204440b831323c2472484e94031b3e33443af8ef505b658e4a978f0923fa175c94b95750a460f3c6d28eae99a3505c5b69731231a211c7908f751082211433496ab0ff6151c3ed933d239233445ac963915a226f48a193e71ac21cbc9d895972bea537c52b914722a220cc18991e122fe27545d48c312806367c610904317be20dc52396232dde5944949902728024f3c93a93e92d6e4f045de8bc099a346344238f212e6221147ba8841062619a4b5587fb0a8e1f6c99e91e12392500c6cf827719a255141169497106d367e33497310ff620d46cf948f244d3c86790883f231a3bd4790918d108e20d441b8845063220cc97392e9270a45fa77ad6ab04ee211c2a397310ff620cc2e488452a8a08bc83788410626077c15192e7213a0b6c77a952f205233f42028f431c4a5822790d6ab107e09dc8c688472e623c846689545045e08b48378841106e417ca4b4f21907e20dc4228319282e20d438696ab04ee4634423854710661724b988f211082077c8d687991b3e45f41eb94bb2daa3c8c6fa526d83be211418982772e62505c30e926ca0bf505cb9887992d5609dc4229545045e334430e82a920be38a477994812a0d49b632496d524da414a790c833231a211c41a8f212e62151cb55906f0d0619fc722941b2c9946368c696391066172442296ab22520ac4a4396c3107620fc2089731106e0c64b0093571fe64b9c7a392a105c204ac99588352a8a4b7caf6902111da05c49ae8fdea25344a4912883aa2535cc43cc96391066172430e84df10065b0c8789129290d48966189225231a54a4b1c8ad1137a295c8a394172e621e649f38833107e10448218ba9108a5aac2e48bdf0c3a450c41b8a472c4635dc15290952596521c9148f472a8a5b0c96f8aa72b2e4174af695f50cd223b48a88a8f16b248d4a19912f24ea409c9f48e1d1db230848fc922b1882310c7a68ff527821e148be8cd7230e4e1c9d94d77937a54a452b8a472c4620dc6189225231a58e4568914727ce2ea441f96ab10661724b98861d2286210460f8f9724622d64acb95f522a247e43fd8d771022205c38f90f52c5e3e6c2eb905d1e120a04a4383532a893b6641f8f471fbe3b643a0873b1afe49e482451f9ad56410ca0b8b6d137a450cacb95f529be5944ac8cbdf204e56445ef91f91cf640d48b194cd27d22ef492d5225a31a54a4b1c8ad1137a295c8a393e7107e410c5d496ab17be505c5b691432e6220cc41a89d31b3e48946bc92fb2c6a45f4a2e8aa72b2e5aec7a68b592bea44bc8a89027106e57fc9498a472c6649d49f48e1d22d647e473d90352cd2458aa94c8452a523bac41b5529aa5254ec4205529a82e48c441d97310f32463441f87eb106654a420888452d56172430e88371ef645d4a6293572a820af40a981512caa54c482f8eb31f5a46bcadd915d2b3201a4754870f20ba4c3c6c1954eacab5cc43cc9541106620d4b2a8d9f2afe1c348e294252e7a3c12b2ac8350e1a59528c6d6ab2cbe4634a0d88351e2220cc2e48f3d10893c46618941716da5cc442296ab231a20d47888b592cbe506c56889d31066295c6bc822b04ee50f49808d9f276e4a4c30e879907ae1924b1a9225106e0c647ea9617108a5aac8c688352e6258d4b2f941b28ba570c60f89bd2286274c41992fb27ce381473c9597282e2b44afa915116da2d64a6f8d9f1e9a2a9c52b8bdf151e549c523972f2a2653d46668cd921c55176a0b88452e6220cca2e85471a653c4642296ab231a20cc41a965f283608ac13b943d0b9254ec42093011e7a5aac8c68833045609dca1e8f111dc65cc46cf91c5106a58d43cc861d106e3deca6292791b26054c2868d7a9e7b3cf499556abad5620fcb9893d92ace210441996ab107e1bc433288452c720a94889883b212a437c41b53d9908e4f6440d96391079559eab396391079559eb55883f106619943f59567282e5cc4a4294d32a8d5aae41996ab08ba58e441e56ab90665aacb1c9720ad57211cb1c96aaae43505cb988799106620f42e4972128d6508c41996ab21aa5c8441996ab107a20dcb988f1d211e4e8491893951bfa396a847d4172e42423c1eb89d5106620f42e497310f323c747f49485272e3e5c4de914728d64f9cb558ad1108a20dc18c861d16da2a9c80995f522a253246fc8d3b080a38642a291c52266576ca4c8f3b02de2a3c8558ff3292e5404095823103ae436cb4690112ebe0b8460f91a309962eac89d8c312bbe5a3c9eb8f7d199a599c9239166a993505cb90908f07ae20cc41e85c92e621e6478e8fe9290a51acb558ad1108a20dc18c86ff0c3a53248e68e3d1be23c5c13b8b592eaa47f43028fff17565b7454789bd14ae451c9f39013282e57d48a88aa7246a44bc8138dfd13aa5cc43cc8837108a20cc72d8c312a823ff480394332cce57cc60f82a529b608cca4b55f3ae623e5c9239166a84720eca1196c32be613ec4098fe929925222899c50b0a2244ca72dc8451cb605c4835508f906620f42e494172e621e6478e8fe9290a4e5c84788370dfe187442286472b925c9cb9a95af29a6101470c88130d9a3c0c76095111bb25b1cadb8df51df25ae43f08da8ae4320cc41e85c9282e5cc43cc9485106e1874422953b1082) (ReplayFast.packedGroup 4 0x4f9c5478ad1107a451c84a9731089e3b446fe8f1d184238a441f9043175226f483293e7250a505c812956f2d562f7c9e78aa7107657d44ea8e452bc2468c8de93d724b648f26feca8f107a2b444de93e7282e5cc43cc918d1066116476896ab177a30c4714883f20862ea45ef861d264a3a746fe87211b7630846b2968b2ded37f68c6883d10664c946fe8e29107e116474e883b108a5aac56889bd27ce451c68e82a5282e5cc43cc85c91c8a1044a0a861d106e4b2c095962d2b323d1c8d88e9721ce4df46d38df4a28f26f48a394172e621e648c6883308b2115476896ab186238a441f841120862ea45b68841183e3e5c8e692312a823c745ac9013264a3a74afa961322a2537c35b8feb2b2145d64229175054a47228bad18d106620f422c8e451c5220fc2089415108a5cc44208f1d264a3a74ac288372b3245d47b0959a9c8b20cc8c68835089e58e441e4e299c52211472288351e422104151965f2d563bd4b5a883c9c8b20cc8c6844f2c7220f2714d639107a20cc8c684552cbe211cb9884591d8a3c8442081df2d5650543fd861d1c5239141178ec323da5b6c3cc90f51db63bc41e7926c9e433c84b98965f108e20cc8c694152d5650a48374f21ac7220f2b2fc833231a5054b55965ea31b4634b1c883c9db7211418997310f32)) (q (ReplayFast.packedGroup 3 0x581c8b788369e3b463441984592d5638a441f8411282a5cc44208f1d264a3a74ac295992c0220da775c8452d563bac41b56ab9c5220fc8c68f432c725aaa7a1c8470cd21f6c7a19731108e1fec419845508b23b127a1d63910793b167628f42ad5720f442296ab15a226f49f39147231a410c387962d259620da821ce29107e410c419918d2d5621145de8ba9137a45d483293e7151e4a14a0b8ad1204a55bcafa883d228e0c4c15291e12e621e6422c84551da230c45ef861d16da37f4822880309be17749768d6321e243e42928f4d1b563e74b0182391b7a3fec7a38b59154a38bcb084dfd906646345de89bd22ea) (q (ReplayFast.packedGroup 2 0x20fc7a19639107a2114b5582b11dd6521cb98879922de200c29c85dd1ac63c74b0088369e3b5cc4b558f1d108a425416f82db06260ac477594870f32463476888330b9238a441f8411282a566488696071f8a4a047858eaf280945be41e96ab1076581cb008836ac0f5cc4b558f1d108a4254170918d1da2) (ReplayFast.packedGroup 0 0x20e476e918d1c52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000809000000090000000000004000000084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000809000000090000000000004000000084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000809000000090000000000004000000084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 122, 172, 175, 204, 207, 215, 234] 0x40000809000000090000000000004000000084024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

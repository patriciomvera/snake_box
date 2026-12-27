import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3846e89d)) (.fork (leaf 0xf21a424829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0xb155b2b4)) (leaf 0x1c230450891))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x2023f47a8dd)) (.fork (leaf 0x12e23c44887) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x12681c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1e43b857) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc958b240)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2644b817) (leaf 0x14b866))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xf3de03be)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1da3a4728e3)) (.fork (leaf 0xe21bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe20c416829) (leaf 0xbc5712e0)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a625449883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x129822)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xa213424845)) (.fork (leaf 0x1422744d88d) (leaf 0x153876))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfcdf23e2)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 7 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 19 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xe21b43284d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b886)) (leaf 0x16a29451885))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x19623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe25bd24e)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0xfe1f43d86b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd0599244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x13225c0c817)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf85e925a)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0x1e21c436851) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xc257d23c)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1aa2744c895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeedd63aa)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd95ab354)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b23244c889)) (.fork (leaf 0x14227c4b88f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x103e00260)) (leaf 0x1c236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 5 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 11 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0xf61ac3182b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb4561234)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x15222442809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa3b46686d)) (.fork (leaf 0xf21dc3a869) (leaf 0x124641274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xccd92242)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422644b819) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf5de43c6)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1d239c718c7)) (.fork (leaf 0x10616f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbf57723a)) (leaf 0x1622a453829))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x43)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x12a824)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd75a7248)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ba2744681d) (leaf 0x15587a))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1005f925e)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 19 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x2023846e861)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xba56d2d8)) (leaf 0x1ca2d452885))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x19a2b446885) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23b4688b1)) (.fork (leaf 0x102a03) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd2d9e33a)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x620b414825)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xfadee3da)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfa1e43a855) (leaf 0x11de34466))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc5d84306)) (leaf 0x1131ab))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x10a20c02803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf15db256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14a23444885) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdbdb024a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1422744c821) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x106e06262)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61bc35863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb355f2bc)) (leaf 0x1151a1))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x15226444885) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xdedb636a)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xf21dc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcb58f240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644b895) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de23c2)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1da394718a5)) (.fork (leaf 0x1de1fc3886f) (leaf 0x115623444))) (.fork (.fork (leaf 0xe210418829) (leaf 0x11d80a)) (leaf 0x1622a4538a5))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x5a034)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe9dcc252)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd65a5246)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc21742884d)) (.fork (leaf 0x1422744a88d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219431825) (leaf 0xfe5f525e)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xe21b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb85692d0)) (leaf 0x16a2a452825))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x13a23445885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c124e)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1e23bc748b1)) (.fork (leaf 0xfa1ec3583b) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd1d9c336)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc21741081d)) (.fork (leaf 0x1762744d893) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xf95eb3d4)) (leaf 0x1aa34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x138840))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc3d802fe)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13225442815) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x10f1fb)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12589a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4608b1)) (.fork (leaf 0x1822844f89d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x105603262)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xe21b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb5d642c6)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15226444809) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe0dba372)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xced96242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1a624c29813)) (.fork (leaf 0x1422644a819) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf75e725a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0xe21bc34831) (leaf 0x13783e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xc157b2f4)) (leaf 0x1622a452829))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x73)) (.fork (leaf 0x16a2744a893) (leaf 0x14785e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xecdd23a2)) (leaf 0x38c3986b0ce18e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0xfe1dc3783f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd85a9350)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xf21d434865)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15687c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x101dfc260)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 17 3 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbb56f238)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023fc788c1)) (.fork (leaf 0x1622844888f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xe75c7250)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2023c468871)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd45a1246)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152874))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf03de)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc7d8830e)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x11221404805)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf25dd3b8)) (leaf 0x1131cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x3105209411822042804) (leaf 0x13f84e))) (.fork (.fork (leaf 0x18a15422805) (leaf 0xdcdb224a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x119802)) (.fork (leaf 0x1c22844e821) (leaf 0x63e))) (.fork (.fork (leaf 0xf21c434849) (leaf 0x108e0a264)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 3 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 18 7 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61b435863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xb255d2b8)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f47687d)) (.fork (leaf 0x18e23c43883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xde5b524c)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xca58d240)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd212414809)) (.fork (leaf 0x16e25c49817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e13c0)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1d2394718a5)) (.fork (leaf 0xfe1c43784f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21041882d) (leaf 0xbd5732e4)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x4c018)) (.fork (leaf 0x1a626c4b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xe8dca252)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1fa1f43685d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd5da4246)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe21a428849)) (.fork (leaf 0x13a26c4a88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12f8ae)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x10d1df)) (.fork (leaf 0xfa1c43684d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb7d68236)) (leaf 0x16a2a452885))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19626c4788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe35bf24e)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x114a27)) (.fork (leaf 0xfe1f43d83b) (leaf 0x128649490))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd159b244)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xf8dea25a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2394648a9)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x16a2644a885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd9dac356)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x158880))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1318b2)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3846f8db)) (.fork (leaf 0xfa1c43686b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0xb4d622c2)) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x19226448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe05b9370)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xcdd94242)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x19e23c2780f)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x12d8aa)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc36851) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc057923a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x64048)) (.fork (leaf 0x16a2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xec5d1254)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x18210418821) (leaf 0xd7da834e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 17 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1c234450861)) (.fork (leaf 0xfe1c43786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11c888)) (leaf 0x1171a5))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x19e27c4780f) (leaf 0x146685286))) (.fork (.fork (leaf 0xe214424811) (leaf 0xe65c5250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x2023c474871)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x123896)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe21a418829)) (.fork (leaf 0x17626c4981b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xfb5ef3dc)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf21d432855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc6d8630a)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x5209404805)) (.fork (leaf 0x16e2644b893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf1ddc256)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x2023f47d87d)) (.fork (leaf 0x18a29446885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xdc5b124a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x2023fc788ef)) (.fork (leaf 0x1c23045089d) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x132834)) (leaf 0x1fa3846e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 3 1 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 6 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fa3746685d)) (.fork (leaf 0xde1ac3182b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x11a884)) (leaf 0x1c62ac528a3))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x13222442809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1e43b837) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x121812)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0xbe57523a)) (leaf 0x15229c52829))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5d03a)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xeadce252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x124818)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1ba2844e88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda19431845) (leaf 0xff5f725e)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(inc h 4 1 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb956b2d4)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x19a27446885) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1288a0)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1e23b4748b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd259d338)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c228430821)) (.fork (leaf 0x13a26c4581b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xfa5ed25c)) (leaf 0x1ae34c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1181e9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x11d633270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4581300)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1201c02803)) (.fork (leaf 0x16a2744a885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1141fb)) (.fork (leaf 0x3043085109211421841802) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca12422805) (leaf 0xdb5af24a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc608bf)) (.fork (leaf 0x1c23045089f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x105e04262)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1fe3846f85f)) (.fork (leaf 0xda1ac2682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6d662ca)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1922a444809) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12789e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x122814)) (leaf 0x1161b1))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1322540c815)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf7de825a)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21b434851) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11e88c)) (leaf 0x1622a444829))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7c078)) (.fork (leaf 0x13a2644a885) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xeddd4254)) (leaf 0x1d2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd8daa352)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19a31446885)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x102dfe260)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 1 7 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 11 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1c437867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820c416829) (leaf 0xbbd702de)) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023f4788c1)) (.fork (leaf 0x1a625c4a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe7dc8250)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xfe1dc1f837)) (.fork (leaf 0x11419b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d638c658ab)) (.fork (leaf 0x10c175) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x120810)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x5a09406805)) (.fork (leaf 0x1ae2644b887) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf35df258)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x13666527e))) (.fork (.fork (leaf 0x102145) (leaf 0xdd5b324a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xb0559232)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10960b264)) (leaf 0x1fa3846e8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 2 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3846e85d)) (.fork (leaf 0xde1b435863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xb1d5c2b6)) (leaf 0x3403805089e13826048020))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x2023f47a87d)) (.fork (leaf 0x14e23c43883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19214424809) (leaf 0x12689c)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1e43b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc9d8c240)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1322240c809)) (.fork (leaf 0x1ae2644b817) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10915d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1d2394718c5)) (.fork (leaf 0x1de1c437867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xbcd722e2)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x42004)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1298a2)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd55a3344)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x19231c24847)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12f82e)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 0 4 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 3 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0xe21b43282d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb7567236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x15626c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe2dbe24e)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x10d1ef)) (.fork (leaf 0xfe1f43d85b) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd0d9a244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14226410819)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xf85e93d0)) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc2d7e23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a2644a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b826)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd9dac248)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d232454889)) (.fork (leaf 0x1be2844f88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x131832)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1121dd)) (.fork (leaf 0xd618c2582b) (leaf 0x10c611420))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb45612c0)) (leaf 0x1c62ac538a3))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19222442809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe05b924c)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcd593242)) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x15e23c1780f)) (.fork (leaf 0x1b22644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xe21bc36869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0xbfd7823a)) (leaf 0x15229c44829))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc3)) (.fork (leaf 0x13a2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12a8a4)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0xfe1ec3785f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ca38c32863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x130830)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 1 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 4 4 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1c237450861)) (.fork (leaf 0x1da1f43682d) (leaf 0x13583a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11c808)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe218428849) (leaf 0xe5dc4386)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b458871)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x123816)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x15229c14827)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xfb5ef25c)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ea1f43c875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xc6585308)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x3205404805)) (.fork (leaf 0x1aa2d44a885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf15db3b4)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x18a29444885) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca13422805) (leaf 0xdbdb035e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x2023f4788ed)) (.fork (leaf 0x1822844e891) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x107607262)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3184b) (leaf 0x133836))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x11a804)) (leaf 0x1c629c528a3))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19226444885) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b724c)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3c47686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcbd90240)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xba1340e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1de1c43782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x11d88a)) (leaf 0x1d22a4538a5))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x5b036)) (.fork (leaf 0x1a626c49883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3dc5b877)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x10113f) (leaf 0xd65a5348)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe21b42884d)) (.fork (leaf 0x1422744a81d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfedf625e)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c237c50861)) (.fork (leaf 0x1da1c43684d) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb8d6a2d2)) (leaf 0x16a2b452885))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a27446885) (leaf 0x143856))) (.fork (.fork (leaf 0xe214426849) (leaf 0x128820)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1e23bc688b1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd259d244)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1422741081d)) (.fork (leaf 0x13a26c4981b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12e8ac)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1161e9)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc458123c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf05d93b0)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x110a1f)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xdadae24a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1822844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x105603404)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb65652c8)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x19226444809) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12781e)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xcf597242)) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x420740c815)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf75e73cc)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ee39c718a7)) (.fork (leaf 0xe21bc28831) (leaf 0x1378be))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11e80c)) (leaf 0x15229444829))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf3)) (.fork (leaf 0x16a25449885) (leaf 0x1478de))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xed5d3254)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231444885)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1025fd260)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ce39471863)) (.fork (leaf 0x1de1c43786b) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0xbbd70238)) (leaf 0x16e2a453827))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f4788e1)) (.fork (leaf 0x340580a012223044010) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c738c)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1e234458871)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd45a1340)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe21b41882d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xfc5f125c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1f63ac718ab)) (.fork (leaf 0x10a175) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc8589310)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x3a05406805)) (.fork (leaf 0x16e2644b887) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c8a8)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdcdb2362)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x119882)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x108e0a412)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 3 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3182b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb2d5e2ba)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f46e87d)) (.fork (leaf 0x18e29c47887) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdedb624c)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fa3c4768cd)) (.fork (leaf 0xf21dc33857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcad8e240)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1c43782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0xbdd742e6)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xe95cb252)) (leaf 0x3883906a0cc18a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ba2744d895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219431845) (leaf 0xfddf425e)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x116a2b)) (.fork (leaf 0xfa1c43682d) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe3dc024e)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd1d9c244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xf8dea3d2)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc3d8023c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1aa2644a885) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xefdd8256)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ea1b)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c236450899)) (.fork (leaf 0x17e27c4b88f) (leaf 0x158900))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x104e02262)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xe21b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xb55632c4)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1922a44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe0dba24c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xce595242)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3205c0a813)) (.fork (leaf 0x1b22844c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf6de625a)) (leaf 0x1a233464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c718a7)) (.fork (leaf 0xe21bc34851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc0d7a2f2)) (leaf 0x1d22c4548a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x6604c)) (.fork (leaf 0x13a25449885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xecdd2254)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0xfe1dc3785f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1d638c35863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1015fb260)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x20238450861)) (.fork (leaf 0xe21bc3584f) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x620bc16829) (leaf 0xbad6e238)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe6dc6250)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a458871)) (.fork (leaf 0xfa1ec3a83d) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd3da0246)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17626c4581b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfbdf025c)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc758730c)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x9211404805)) (.fork (leaf 0x13225c49817) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf1ddc3b6)) (leaf 0x3943a86d0ce1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x18a29442805) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422805) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1822844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219424829) (leaf 0x108609264)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 3 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 18 6 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fa3744e85d)) (.fork (leaf 0xf61ac3184b) (leaf 0x10be10266))) (.fork (.fork (leaf 0xda0f416825) (leaf 0xb3d60234)) (leaf 0x1c62cc528a3))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1922a444885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x106a0b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x121892)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x12223c0880f)) (.fork (leaf 0x1b22844c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xf5de4258)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10416f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xbed7623a)) (leaf 0x1d22c4548a7))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x60040)) (.fork (leaf 0x1a62cc49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xeb5cf252)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x112a23)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x124898)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ba2844e81d) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xea19431845) (leaf 0xffdf825e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 1 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 4 2 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1c237468861)) (.fork (leaf 0xda1942682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xb9d6c2d6)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a2344280d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe55c3250)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023c476871)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd2d9e244)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1c628c31823)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xfadee25c)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1de3b4758e3)) (.fork (leaf 0xfa1e43a865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x3543a85d0ae1562884502a))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x2a04c02803)) (.fork (leaf 0x13a25442815) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf0dda3b2)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023f47d8f5)) (.fork (leaf 0x115183) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdb5af35c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822844e899) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x106605262)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 15 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 9 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfa1c436865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11b806)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13623c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe1dbc24e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122894)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x13a2540e815)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf7de83ce)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xe21b428831) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc1d7c23c)) (leaf 0x1d22c454829))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7f07e)) (.fork (leaf 0x16a2744c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xee5d5254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd95ab248)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x16a2944a885)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15787e))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1035ff260)) (leaf 0x1b235464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ce38c51863)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x620b414811) (leaf 0xbc571238)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f4708c1)) (.fork (leaf 0x1a626c4a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe7dc838e)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd4da2342)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfcdf225c)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3c4768eb)) (.fork (leaf 0xfe1e43b867) (leaf 0x139842))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x120890)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x9a11406805)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xb0d5a2b2)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x10960b414)) (leaf 0x1fa3846e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 3 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 10 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x383c7e48ed71c0e3f445558a3b158a29445708a65158229dc5538a87152d3f5e7eb8fc915313f5e7eb8e0f15113f5e7e98fd714f13f4e7e78fd314d13f3e7e78fcd14a53f3e7e58fcf14813f2e7cd8fcb144d3e6e50f8f9b14413f465678fd115993f667ec8fc91c1e3f5c7e98fcd1f9e2b8c5728acd159e3b5c5628e0715562a645448a7914d2294c51f8fd19466260c51a4e07959e2b3454e899d153d3b5e5678acd1566268455a4fd99fb23f4c7eb8fc91c1e3f347e58ac915962acc55a8ed714a629a453c8a8915322aac5568a9d153e2a5c5438a7714ca29447038a27147628cc51a80eb0b162512703ca1f1c0e288276bcfcf1f9628fc5208a35144e3b5c5104fd99fb23f247078fd71fa63f347e78fcb1f8e2abc5588a9d15322a2453c8a6714d2296c5298a3f148228cc514801b141628427e9cfcd1fa629527e6ca491f3a292a7eccfc91fb22a6a7e4ca8d1f4e2a3a7ecce0f1fb22a2a707ca7d1f3e29fa7eccfd71fb229ea7ebcfd71fa629ac5368a5b14aa29247078a4a9fb33f647eb8a6e9fb33f647e48a589fb33f647e68a469fb33f647e88a309fb33f647ea8a1c9fb337dc6fa8a089faf3f247e98a569f933f347e48a449f9b3f447e68a2e9fa33f547e88a1a9fab37d46f98a069fa73f247e78a429f933f347e48a2c9f9b3f447e68a189fa337cc6f88a049f9f3f247e58a2a9f933f347e48a169f9b37c46f78a029f973f247e38a149f9337bc6f68a009f8f37b46f589fe9f873f0c6db4fc59b6a3f0e4ac8db29f6f3edc6454fc19f6e32227dfcfb7190d3ef67db8c849f773edc6414fb999023ede4a88c7e9f6b00244eb800a9f6700244ea800a9f6300244e9800a9f5f00144e880069f5b00144e780069f5700144e680069f5300244d7800a9f4f00144cc80069f4b00044ca80029f4700044c980029f4300044c880029f3f00044c780029f3b00044c380029f3700044c080029f33256c4a9896a9f2f25644a889689f2b254c4ad89669f2725444ac89649f2321f40054f8f90f6002a7c6c87900153e2e43b800a9f1321d40054f8790e6002a7c2c87100153e0e437800a9f03216c0054f7f90b2002a7bec85700153dee42a800a9ef3214c0054f7790a2002a7bac84d00153dce425800a9ee321240054f6f908e002a7b6c84500153dae421800a9ed321040054f67801620fc0044f65801620f40044f63801620ec0044f618fe6001a7afc7f1000d3d763f780069eb71fb40034f598fd6001a7abc7e9000d3d563f380069ea71f940034f518fc6001a7a7c7d1000d3d363e780069e971f340034f498f96001a7a3c7c9000d3d163e380069e871f140034f418f86001a79fc7c1000d3cf63df80069e771eec0034f398f72001a79bc7b7000d3cd63da80069e671ecc0034f318f62001a797c7af000d3cb600387ad00093cae00387ab00093ca600387a900093c9e00387a700093c9600387a500093c8e3c880029e431e3c0014f1f8d0e000a78ec68500053c6e34180029e33186c0054f178c32002a78ac61700153c4e30a800a9e23184c0054f0f8c22002a786c60f00153c2e306800a9e13182c0054f078bce000a782c5e500053c0e2f180029e0317840014eff8a9e001a77ec54d000d3bee2a580069df315240034ef78a8e001a77ac545000d3bce2a180069de315040034eef8a7e001a776c53d000d3bae29c80029dd3000c29b80009dcf000c29a80009dcb14940014ee38a46000a770c52100053b7e28f80029dbb141c0014edb8a0a000a76cc50300053b5e28080029dab104c0044ed388220022768c40f00113b3e20680089d9b102c0044ecb88120022764c40700113b1e20280089d8b100c0044ec387c60022760c3e100113afe1ef80089d7b0f740044ebb87b6002275cc3d900113ade1eb80089d6b0f4c0044eb387a20022758c3cf00113abe1e680089d5b0f2c0044eab87920022754c3c700113a9e1e280089d4b0f0c0044ea380120f040054ea180120efc0054e9f80120ef40054e9d80120eec0054e9b80120ee40054e9980120edc0054e9786c2001274ac35f00093a4e1ae80049d230d6c0024e8f86b20012746c35700093a2e1aa80049d130d4c0024e8786a20012742c34f00093a0e1a680049d030d240024e7f868e001273ec345000939ee1a180049cf300141a080069cef001419f80069ceb001419e80069ce7001419d80069ce30c8c0004e6f86420002736c31f000139ae18e80009cd308cc0004e6784620002732c22f0001398e11680009cc308ac0004e5f8452000272ec1850011396e0c180089cb306040044e5782fe002272ac17d0011394e0bd80089ca305e40044e4f82ee0022726c1750011392e0a880009c93053c0004e47829a0002722c14b0001390e0a480009c83051c0004e3f828a000271ec143000138ee05a80049c7302cc0024e378162001271ac0af000938ce05680049c6302ac0024e2f814e0002716c0a5000138ae05180009c5302840004e278002027c0014e25800202740014e238002026c0014e21800202640014e1f8002025c0014e1d800202540014e1b80da000270cc06b0001385e03480009c2b019c0004e1380ca0002708c0630001383e03080009c1b017c0004e0b80ba0002704c05b0001381e01a80009c0b00cc0004e0380620002700c02f000137fe01680009bfb00ac0004dfb8052) (ReplayFast.packedGroup 6 0x73a8a6c9430a5a452e39c84f8a2930cac2315147856a0a9c88391458d3e25328a1c18f0326250c8a0c56d0d7944fe8858468a27b062c0ca910aa0e3252c83886d6a27715b431286c4a2730a6c1228427043544de133894aa26b202c870501d92ae255439d901ca25744ac6985133a25634ba894d1291b0944c68958d32a25f44ac69a512da252361a895cd2b1f5a34b2894cd811f66360a869c66521a5449e0eb89b503a1449622f845d03a5448e1c3836507614486157894b055e0a9c15a894d0d3e1b52877d0ef1a8d447e8778d44a23b43bc6a4511ba1de352a88ccd590736356a88bcda10892368a88ac6fd0e061c144a5895f0906099a889c2430d22075a888c36f0695443e4a391051f2a16a42ea510d9f620f52885c43d086a3e5a884c7030e5d441e37b894ca20b15642b88f94a20709bc4a551019f5611c41a550ff87f6074287ec95f09c63b2c21e8f96a1f716c4090894ca1f3253c2f7872aa1ef1bf439750f58e121cba879c5ef0e5543c63fa87fd1f2943be6a08faf1a8543b62fe872aa1d7230c4a4507b8cd241ea874c2af05c1439e4a7816d05ad43967628ecf04453b1e7638ed304453b2e2718ecb09cd438e3ff90e1911e244286fc1930d79437640d8f94a1b71fe44038f94a1b3062c0ce81d6a1af3d3c2bf8f4912960abc86ac92b12bd434e3318f98a1a32524867c69f0d8543367f485650abe432e09a90c98106250a863c69f0d85431603c806f12c142ee71890bb1cfa0eaa726c1cd039e3934861cec11f2d43062968782a17f207c49550bd809614444a150bb875a0eac7428e891f2542e620080550399428e1fc90a2a16f0ccc23183ab098a244485ac8910856255a859cec91d9e11a2858c1670be2251a857c3b113920eb2856c46913961192855ceed1f2942a64a586d70da21a8c853cf491f29429640a8f94a1470ccc23250a192961a8431e86d6a13f3fa40c986bca0e341c484ec6391f31426e15082bd2029426621390978482118a84ac4fd1285424e3c98956a1230ddc1b989470a66255a847c62d0c3e3e62846c1990435422e25388e112bd4226111908783c207a47cb4f8392be234449b892d1f062462842c94d11b616e437b5083928e200c3ff81392103022c4ab507f928a15d42aa85a2a0fb13a44af507b8cda07947cc90799f663e5a83bc945009a01644a190758aca1672839c4e712bd41c64a586370d421b5a837c9490c4a41b62b286bca0d7253c80b872aa0d305940b490678e56253a832c165129d418e6f48df89fdb3fb468250619fda340a82fcfed1a0141767f68cfea0b73fb467e4e079c0e2f4282cce07179d415e7038bcca0ab381c5e550539c0e2f22828ce07178d3f667ec8b609fbb3f745a6504f9fba2d2a826cfdd1691412e7ee8b46a0933f745a24fd59faa2c9a823cfd5164941167ea8b22a0873f5459050419faa2c7a7ebcfd7162940fe7eb8b129fa73f4c57b503d9fa62bd27e7cfcf157d40ee7e78abc9fd73fac55150399fd62a827e4cfc9152540de7e48a909c1f383c54150359c1e2a027e5cfcb14e53f967f28a60a0673f9452f4fcd9f9a293a818cfcd14993e6e7cd8a24a05f3e6c5114fc79f8e284a816cfc7142140ae6f589fca053256c472502792a61dda812c9530eb1408e4ad86aea043254c276501f92b211e280ec95105f5406e4a1802112da008a80cc45509ae0eca80bc5ff02c2251280ac72f129d404e28485192023009c4a1500f8d3e4024806c4831295402e4a684a503c2094c14550098d3e1aac803c26d129540164a490038c461af2800c949055e0a9c4a5894d0d3e1b027ffc16d02ca25144a385170abe16727fec50b12853fee4a9894312ae0bd43a34ff992aa0b9419483049fef0b941824ff591aa24527f9c23d04353fc66fd89609fdf10ec2218f969fdb33e47d28cfa9c0f2f0c7d18bc49faf3f4c57d8fd71c0d3f9e06e80df12963e4c2c38fab1f293f4e7e78fd31fcd3f5e7e98fd7158d3f3e7f58fcf15493f4e7e78fd315513fae54e8a9f1fd33fa44a385630ade251406289429fd3032406089430ad225127f3cac315b62b7476b8abc9f9f3f3c7e48a949f9f3f3c7078a849f9f3f2c7e78a749f973f947e58a629fcb296c52e8fdf811a251c297808912853f667ee8fd9169d3f765a08fa916853f667ec8fd71fa62cf45958b2d1fc63f7456f8ac5158e2acc55a8aa7153a2a7c074858912893f767ea8fd91f963f3c7078fd31f922cf47f18b3f164e3f845898af91fba298c53a8fdf150a2a545544fe3965a2cac56689a3159d3f865968b2b160226ac5814fdf9f963f3c7078fc9165a2cac57c8afb15ce2ba456d8ac31fba298c53a8a85152a2a9454e8a9f024616fc4a34fdd95d22b9c5968b2b14b6297409285c1128d3f667ea8fd916513f5658d8fa116393f667ec8fd31fae2c5c58c8b0116063f545538ac71c0e2be47edcae7134e2ba2703ce0715bd3f565818b01153a267c54f4fd79fa63f5c5564fd39fa63f2454b4fd39fa6383c5434fd39f9e3f4c53b4fd99f963f627e7cfcb1f9e29927e5cfcb1f9a29427e5cfcb1f363f1c51d8a3d146628d45128a11141625e45064fd99fb23f3c7e98fd71f92383c57f8e0715be2bf45748ae714ca29dc5438a97155a2b1c5538aa9153a2a7c54a8a8514ea298c52d8a5d025217144a34e079fae3f2c7e68fcf1fa6)) (q (ReplayFast.packedGroup 6 0x323439d8c8ea4c7011c0e6526581a603644b05277a3d2073a903c94b1d0a3a0c132521b8aaa1b027c3c6d51295495692a8f8f1f0e2464875921aa42725342da86a9220d486e1fd8492a41b143c4a1523f92ae1ce42988788a4ab49544a3833312aa0cb44ab83391f0e3e4414f923f12861ce43c48fdf0a6248342138241043d48fe91f89451f223e1c19c832d0666255492a894706ee05a414f921b24260ec49039277129a1994336926524c648744a7824323c2482c4a4872f1fd206649075277928e49dc8f75207928e255c7d58471018e0d2c8ba82f91fbe1e2293bce8307f61252939c2db129d48fe7c88f8706720cb4199895524aa251c1bb8169053e486c90983b112ae48fc3329273129a1e2439c873b128649e405e91ef1d0a011c081523f9f223e1c4a3920d048248fa939c9471fbe14c48ba80bd128549567c78f87065a255c92a9273128a3e4419c833312aa49d44a192770e7649e4903829b129e498492b92131f16464c14a894d129249644a580db019e3e4c891836512be0ec4381838b125149e61b780c3220149de4ab878d0b9a1e2292cc94d0dfa4962903cf911f0e0ce4196833312aa49d44a18f8f12ae495490385330482498a903cf911f0e0ce419689571016481a8d9c945008e464c74291b2a4c74834931527592ae14b439c8788a4e73e1c1968f8f12ae495492b85ef129e0a6c938c94f0492492291fc29f247d49be7d78f94a4db3d347ca526b8d4a09444a552699b8212146e15267831a065c8855265853648341229263884e47f2930c5c10b86481a90dc94712ae04e409d8fdf12f6486a92fc6c5129149764a38293243a04e292dcde11bc5496634f9106a287450c4a4525782e617dc4a75255901624528f5c69f23d5494e24a895c9ea33d447ca525192ba122424b524f918612fc48c524d85162532925c5a11289492616b894ea48f067c0cd8960a48b0c044b05243929a0aec128828aa1971b043618fe913be432a920c1a103663e5a8cac331232948fe21383390666087c90e8954a47b10b47cb523b848a109c11152399566160455a4eb788ce3adc2315237844a2634111523596c618ec5b251fda3fa088a90ec08b243948ce1fe895ca463255c3c389ef0f0948be1b383711f2548b602a916aa45713e44a1522992be468491152279f9a3f92912d05f195633b46608cd6a44724b44af522192c201040e9521f991a1d14647521d92ae3f7c041921b8f12486639c8942a423484490352178aea15fc7ca5215895a3e4a909cf871f1e20dc41992131229482e10e89bb044948167ef808b240d4666497895ea42709047c88f87106620d49099207086246649068373135a48144a3808b026a04e410f86650cea253408a920aa40b17d4902519985360a7c8cc894ea42719dc9068fdf084e48142fa8947053e090410f521192ae27743c6520f8dba1b12906c66d03d62532902c94f05364812905cfe9135a20ac41b8f8b1f1e0cb490585fd128a45bc4a483b51d060e3c742895f1252479438491970d89482e14b9204a413257c49489eb125d481e3c38956a40b253c4d6824905ad480e494895ea3bb167c4a251e5a3ca4772900c5ef128d47fe4ab831712fe0c628fec97d043d47ee1c3838f1f2547e636b894aa28318948a051f78106063410d51f58e5e1ccc0b382e0a3e347c44a251f3928a05b48f8d1b301b603ea8f7c10d022a3e4a8f6c79510be22f28f5c94b0dfa1b5a8f4c1ab033a3e5a8d9c945232645ac4cb91b2a3cf120c24a5017929e405c39651e5857a1c144a650778b3a41dc28d8954a3c7253c2f7872ca3c317bc1bb9174a3bf0ad4163894f23bb1c2c4a551db811604d28ecc94f055e0b628ebc7d90fbe3e528eac93d111224428e9c11d21f63e4a8e8c1a3035225828e7c7030e5947364a682930511472e2ad86a90d7d47264a38137133604e28e3c945008e02e407e51a1a342232c4a551c5928e021409b51c39296094413651c18626255a801d003129146fe72981e120122532841c801210546f62ee8946a37717bc4a391b981060ddc09a51b792ba036c0678f9308e212628a2d145129546d605c91b381863e4a8d8c8d7095e257a8d7c471092546b646891ab90fe24628d4c5f50761469e18a8956a34b257c38188df1259468e8cf897720214686246895ca33f250c7198e390045467609f8946a33716944a25013928638cc71c90112026012c4a24e7d9cfa3a3c7198f92a33317d44a35197929646443558251129946563cf8956a327251407d897301fd4646135894aa31f1c24381894b129a0944135518d8932276424a518b892a25728c4c69f0d4a461e144894c9fe7063c7f951858d1e1a548c1c18f043546064ab82f1062545fe239895ca2fb0b94189517b92be0abc2419072a2f31f6c3ea8f94a2ef086c1128e531d923e5a8bac135128d45ce214821aa2e3255c4418f8d0f1939360e681911c9945be05f80b71f253d8e31086a70d8d3d9e7b38f63089245544af516d92961a7c38786d6a2d703e44a25169855e0a84158895f129a2354496516792be23543818937125945961828954a2c7251c2ec89e50bb9458614d82d6a2bf0a3c8aec2a705c1456e44b88951f31456623986bca2af09a44a55155913a227c7cc5153851e0a9c16f509d8c6e42728a8c94f12821a3c39550ff8c4618bc87f514f87f6) (ReplayFast.packedGroup 6 0x47d68fa939aa37717fc8dd51e18bfe478283bd07712893ffe0b98ffea6b710949ad51398c4644e29fbc55f12914b762af92dca5cf222497352cd8a2e4b328e5d1cb12914fd68e7894ea28345044a4501782ca405a8c7d1e5231d44ee89d8948a2c345844a75153a2a6253a87bd0f7129d43b6876894ea2233eac88850c7a18e25229f9d23310d14fc67ef808ea7df124c4ae502da05a251a7ebcfd7128d468646b91a0a31b46344ae53ed8e5e253a765cecb12bd4fae146894ca7d30a1c4a653e79f52061a9f2c28312994f8e132894aa7c3138c4af53df8df625329eec72d129d4f6e398894ea7b31bd44a653d7860e25529eac49312b94f4e493895ea7a324944af53cf8bb2251a9e6c02512854f2e0118942a7931b444a553c78df225329e2c6d912954f0e36b894aa7831b4c4a553bf8d8625229dec6c112914eee2ea89469f3b3e7429353b98f16255a9dbcfa70aa13f9e0688fe6a76b3ecc42e53b39f5a1f4a9d8c76712a94ebe7d08152a75b13944af53ab850a25329d4c4eb12bd4e9e3c48956a74b1e344ab53a38eda25529d0cfb1109d4e7e07f89449f3f3e7c054539d85b2253a9cdc2df129d4e6624e895ca72f126c4ae539585ae253a9c9c2dd129d4e462eb8946a71f174c4a3538d8bb6251a9c5c4ff12854e2627d8942a70f04e44a3538581f625129c1c10112894e0607e8944a6ff16744a2537d8d7e25229bdc6bd12914de609d8946a6ef04f44a35375862e255a9b9cfab06954dc609b8946a6df168c4a2536d8042250a9b5cf9f0a754da63b58954a6cf1d944aa53658ed225529b1c76312a94d862fa85d8a0f707c483d535f848a4d76211821a9e2725347888f130df13aae10f821b03d207847558f96a6b70dcc2645359929e17d43965357865a118a9aac0570a1a25129a9c78312ad4d4602480f8a11746c4845894ca69f21944308f98a69b033c06d8f92a6973eac3de4ff792aa0cac0248ff6a6930a84157894d11aa257a940c8991136258a976d2ed25014ae62e991bd1e5e3d5c95c534787f60732802c9490abe40129a2cfa304694d0e1b99341865a0eaa99fc69f232d3e6e7cd8a38a52b4a545eb533da52a2f6299dd29517b54ce66128c28a66f30946155335984a309a999cc4b189d4cc66258c50a65f312c6265293a526317a996d29318c14cae9498c5ca5234a446925329a522348a947d28f1aa54c9e9478d50a51b4a346be528ba5163632944d2891b294a0e9418dbca4d349a46e25285a50a3752992d29517b94c8e94a8bdea6433094616531f984a30ba98ecc2518614c6e6258c52a633312c62a53179896315a98ad29318c54c4e9498c64a6234a44693530fa52234a2986d28f1aa94c2e9478d56a6134a346bf5307a516363a982d2891b2d4c0e94a8be0a6034a4c63352ffa50a375a7eecfdd16bd4bf69418dbea5f749a46e34fd99fb22de297cd223073624c297bc3e90356075297ac88d21014bce4a492c50d7a15cc7ca52f1865a0ed2977c9451d0e03fa976c48512b94bae0f3807324154ba67ef808b0106255c4a187390ffe1e0a973c88b110e420410d52e5810645da971c05500ae1d8a970c08b0862086a96fd1ef05114ace3d187a125654b764a28fe90ada45ac96dc04712854b6631286231286020c84652d78c4a250a96ac95f1e7a3d0449552d389322572968c6310c423e62967c7e1128944e63148625219244e2966c9450a1e14744a192cb817a45aa964ce1712c14b1e249895ca58b25243618ef30d794b0e7ef92bd237a1fec95c52c18ff6485a95fc16d12894ade40592b6a57b3f7c04585d2a5773df47cc4f159efa3c547cc52b99dfa3e5295bc88712394ad64438956a56705b41d552b18c4a188c314894301060872957c8bf0d794ab62d79106a55725248ad929b0d421b127c5cf8b1f314aa64af84a512994a9e3eb90f0a4372524351921aa3434684268892ea54b3bcc88352a39dea3be488352a18d3e1b1294fc4cf12be468494c892aa53b16a42d78f94a537189c30e915aa5330ac4389894aa52f25742008492a07f0c2c18689609faf3a3474b813ca05b3a2474a813c9f8f250c0de81c1004d3f8e25184e69fab250c010896f0049419649e90649f9b17d42fc82d69fcb04647c94fe1a13a1b5a7e8cfd115ad3f667ec8fdd9fba3f847e78feb1f92383c7e58fe51f9a3e6c51c8a351faa250c0278a329fab3f847e78feb1f92383c7e58fe51f9a3e6c51c8a351faa25142868a329fab3f847e78feb1f92383c7e58fe51f9a3e6c51c8a331faa2ce4595903b01de2aca7f0cfe11fa63f5459c8fe315ad3f867ea8b3b208e2ce47f08b0e9fa33f4476b903b15b13f467e88f9b14723f347f28fcb1c1e3f247f58ed715713e6e7cd8fc7205627ec4fc902d141625c45064fd59faa3f5c81e8ae915ce40fc58089a716054a565e9824d17a94a4e949894d252a253c62d82a918b14a4e949895f18b61c4462c529598b6479462c529398b6477c62c52919a3e3eac690528fa51e251c6a783791a994a3e6a7880f1a994a366bc8fb11af54a2e6c592331b114a266c88fb51b254a166e88dd3250a4a1e46e894ca50b374c8d88dd0a50736e48758dbaa4d337046e19269250346844af5269a4d2257293fc37706f2245293ecf9722160f9c232527ba21641f292ad25512b9495e01c8960a4c306bc0d28960a41f))) (q (q (ReplayFast.packedGroup 6 0x250c7f4846308d20ccc19c8955274e142c84a936926c63b6c7708f771e424fcc435941d2842510477b857f2042409472d8ebf1f2d5106a1781cca87f47a40ea543592ba251c1bb8483286a4b4aa1ed353274e3cbc7a98f94a8773e1c86592ed287345fc9cc520992ba064c76391e92482252c9e293c91e1a1a7c976894d24120fa496984b5211150de0268942a3f347e49769397286b45fc865543383263b1c8f4894b24824f149e48f0d0d3e4bb44a69209894a257c0c98ec723d2252c1bb908b27320ec41d584b51cda088c10d90891c16397c041807d035e25844a1839d0c62456c90454318a164d8aa17cfe901ea492c9aac04f26aa250aa16c81f240550ae05d80c71f2550a68fd83b0a84f0154a12c3ff03993f2e4ab87ff0f3a4d4a941d0b30832088a82dd05b1a154a2665d8cd4a09732ec66853279926328a7dccc93195144c68988fb8a6574cac7dc533797f24cda99acbf9266944a68948be8a52b4a545f4528ba5162e6288dcb7f173144765bf8b9ea06b2d5c5b4504996ae2dba820d04120914c5698a903526034c04898d131223a446c9939129a25244b6896928ba60e4a2a865d0cb128d4c1e983904b25123f449414f9b9f363f2a9fdcf9b27f53f3e7cd8fcea7fb3e6c9fe53159f364c5281acf9b20694c067cd9300a2633e6c898511d9f36447288dcf9b22354c9e7cd9326a2533e6c894512d9f3644b2945cf9b25154c1e7cd9306a0973e6c82552899f364a22941cf9b2505489e7cd9226a5fb3e6c97e4fd19f363f429ffcf9b27fd40ee7cd903aa8471c644365421904e1d6aa0fc8270c11507641384eea83722943bc5419914a19c2a0bc8a50c8d5056452869aa827233c3a4541191d623a2a07c8eb0d615036166847ca8170e7c1c15409891e06e2a03c4b30121501647388a2a807239c412540191ce19127e9c4b105953f3e7e78fd2a7fb3f3c57853ff9f9e4ffa81dd03b27f94fee81d93faa44f489c57652fda5fa2bb27e5cfcb15d94ffe9138af2a7fb4bf457953fb9f962bca7e8cfcb1fa14cf699e8ddca5ff4bfc6ed5311a67a376a7e1cda91f854cee6d3933aa6134c246cf5325a64a367a987d30f26214c8e9919310a0574c3c6b15031a646358a7f6cce11fd94c0e6709302a067337c9814e0f996a332281bccb319914c5e65a8cca9f6f3edc64e5313a626327298ed31d262d44ce98e9132a25f44bc8994fc997e6301a982cbf31811381e5d48e06a51f2ea49474fd99fb22e42823cfd9171d40f681e90469fa73f4c9825227a44e2b4a7e5cfcb15a54bf67e592fca073377c6f1502f941640ba7f5ca0d205d4bee50692faa51b4a346ce5311a6223592828d3111ac14a469488d5ea6534ca46ae4fcb9f962ae27e7cfcb1f9d489e7e59226a5ff373c97f533d9b9a4bfa942cdcb25093f0e6d88fc2a67736bc7e14fc59b5a3f12984cd7326114c966b89308a61f345498753239a264c3a7f6ccf71fd94c0e67a8feca0c333cc830532f99e2418282fccef20bd4a4e676905ea0bb33ac82e532d99d2417282dcce720b54c5698a8ca4a06b40d464a5315a06a32427dbcc7d1f6d4c4e63d8fb69f8331e47e04fbb98ee3f027dfcc751f7d3ef66398fbca6034c047dd4fb998de3eea81ad0351f714c0681a8c70a62f312498b5133988e4c5a98ccc4526314c6e621931aa257310498d5331987e4cc2999cc3d266144c68989332a65730e49995035a06a4caa898d03518754c76611931ca25f308498e531f983e4c7a88fcc1d263d4c8660d9320a1df30649905337982e4cda99ccc15266d447688e9338a66b304499c5035a06a4cd288ecc13206b40d45fb511b97f640d681a8be6a64f40d45f54e07977e381a947cbc11c0d41665de9058a61b2eec82c50579772415a985cbb720ad41565da9054a0a72ecc82a5129a252414a94acbaf20a540d681a9294a2532ec481ad035172d44b65cd9035a06a2df2945cb81206b40d45b3530796d640d681a8b54a09740d45ac504f966e413a826cb3520994a26944904aa0932cc48255035a06a4122944d0351665411e5889046a60b2c3c8235045961a4112821cb0b20894a0e9419042a0832c1c8215035a06a4102941cb09206b40d45754fd1a06a2bba7e7cfcf1fa140ee81d8fd0a06b40d456852fd95aa40d681a8ab6a44f40d455d4f9b9f36489a831cde520c549a66f39062a05f27e481752fb93f640ba7e1cfc325f53f167e292689f873f0c97e4fc59f8a4a0a984d30926094a369469288a6134c24983528da51a4a2a984d30922594a369469128a61335dc984528d9aea4a32987d30f26154c46988930ca5234a449475329a6524c9a987d30f22354c46988911ca5234a448775329a652447a987d30f1a7d4c469888d3ca5234a4469d5329a65234e2987d30f225d4c469889130a5234a448955329a65244ca987cd1d261d4c4668d9310a523346494853299a2e4ca27dccc6d1f714c5e98b9300a6334c64989531ba6364c52998d33126594cce9999292a6574cac61b932ea66b303c99a4e079c0e4c0a82cd0592645415e82b9324a0ab415499d5053a0a64cf294ad295175a4142824cb2f2091410658290409f973f2c7f55035a06a40e27e5cfcb1f9140d681a90369f973f2c7075035a06a29c48198a37206140be817902b141d4a1e8d89286a7f33fa48b552c381164b0a865d0cb1291) (ReplayFast.packedGroup 6 0x2d940d68b62a8cf064c0c7937b0aca250aa32c47705d24432922c2ff248941e60f39078a8c71594285937ea14b2064852546181ce03847c9545f9d7a3e5a8bec957010e45f2a2ecae9022e2b9a8bed17d12ad5076a0e8948a8973c3478593c6a14f3bd4853507980e60872a10d1e9226d50c697693c2a8a3395486154479fbe511a840c9550a161ce49b14e339dfe475aa1ac3e507da3e5a8fccd591ffa356aa19cda322aa3682a0ec5ef128e0ddc4ae941d0bfe43348ac83fb27a942fe7ef808b010642fa8a5d14b128542fe915873912ad3ce63fb917f911e24728a5c50b22953ff64108ffc9eef0fdc1f58f96a85b3e5c8f483eb03a54406120822320420752a0ec4270bde50744a3824125b150ee1bb943b018e4402a0ed41d12ba0fd423793eea8af1fdc7ca543ba3de0ec47419398a3770bb488653a7899613549f1541da83a4e9c31591bb1285482672283b0a74f25741fd85ef128e0ddc2ff941d26f2064c8dd842704824e9c4a18223129618c413f944320f62532930d24724c23e5a798ce3b1c6a4f8aa17c079248e3e5c0d781a521893c863aa874d12c551569aa81d2a887253484592a928853ff640f8f94a8b338440068960a83b064c2fe85ef128e0ddc2ff908b283a3dd44ae94591ffa257c49c94550cf21c6c12192e11d8e255c7908955080250bc1d8943f0b1e3cc496a894b241250eca2b86a322b650b47ca4f21928e1ce439a894312f64e1c1128e9704fe50ac4a692131f5a41ec7908f94a85f064ca2a867904863b1c38d85ef0bfa17fca0e895d28b23ff44af89391eea251c1bb908b08020ec4a1f894b285e15d42bf8f7722fe3ce49cc8f9525da42fa7bbcf7721961b3c97c542f832650bca1981d6a8ab17bc2fe85ff283a2574a2c8ffd12be24e44a3824107f64e9ca2a91f912953ff62f785fd0bfe50740c9894706ee3ff433c824325c2255ca1a89551c661ce4a1480c7128550d62fe85ef128e0ddc2ff8ee09ffb17bc2fe85ff283a2574a2c8193128e0ddc7fe89551c6650a406389430c561ce44ab92e1047a50d449e90149c67251c05d8e3312864e1c39c90809ffb17bc2fe85ff128e0ddc7704edb847a0b82a2cc193128e0ddc213824107f6516476d846308d218ac769902104060cdc1938e631286075c9c380bb018e00e474b8e171f2625841c883b0a8b7253476fd07b278d3a4e7498f92a8af064c7d486211f2e250c1f5804d03a540961cb839d12c1513e6678773199940ae6588cad206640aaa1cd0e912955166120821b25c2020c4ab89430e72255475fc33307fe118aa0ec1930bfa17bc4a383770bf617fc2f5908b283a19f4219895d1d7e51642c7859b07620eac8ca943912be24e4a27871b048622b4453821b1d8e488c81288c71efe252c9b28401287d513e4af8939128e0ddc33e8193289e405411e920907f60752a1cce9308663dc47f48193128e0ddc84584a5287250d41c7945728563b7c49e90149dbf25544a6867d1ee2090c456868b1db6086c9b2907b1fbe40943aa874d27b2425476f8962a8b33afc4ae941d086619f40c985ef128e422ca2c895f1272516c38d88b10486229c7fe821b1d8e488c2009025118e50fc4a5545b9d7e50744ae945912be24e42fe84330cfa064c2f7894706ee17fca2d895528a2513c80a823d0436020c812894310be50c2a27c939086619f40c98947289e4aa4381894b129a426ca108957110241e4a2592f72111516e4a383771dc151662fe84330cfa3dc40c985ef128e0ddc2ff908b094a50e4a28943528ae3ff449e90149ffb255412188ad04364d8c0418ffca8af25340c9823d21d23b6c4a59441a0f6510aa1ac4a5129a128495491df129647a48079434a87312944a68fe9080250e434f94409d7f2574a0e84330cfa064c2f7894704820fec76d8ec720420752812c0830116255c4a1888125a141e64a6821d010604a44a193eb25a2093c83c5421928e022c970944b043950762ff85fd0bde251c1bb941d12ba0eac2c78193084e09041fd8ee1274e4d0c19c8edb28aa25544a5943b0fb21a7c351894d287a09fc7ef93869e4316e49ec4f77a2b63c34865502b998a330466d8cd7265e4a4c6888d0f205641446b69324a83b25741fd85ef128e50749d3894aa88325744a5848323154e9e0c9842704823b6c769943ea83b17f42ff85ef128e5074a2a8fe906ee4e9ca2091f91272257c252894d0d3e50e28fcc193128e0ddc8fa81d523f23b6c25a93d4a3f3097476982772482253434f91f8a88308f449e9014a8730ec4266943927794e9e0c983772116426421382411dc20ce41968edb08d225549d38ed3288216342bd857f26c64da47b68f771e424fcc4359421204a3afc7cb81e503c25112a2ac193289e4aa44a58241287d4aa637e87092551514e0ed8f96a8a346541d5544f894212a44af944d8e062532a25c1f904fe4e1aa24c32d07554e9e9d3921d288f19ec10d5445929a510e34f93c6a043394c7cb83e71d8211a276dc223044e18ac864541d9fd2064c2fe85ef128e0ddc2ff867904864b84213821b1fbe020ca0e859b07564254770833912aa4d4c3ec890d287a3bfc865541d8bde251c33c82430326109c10d8083128618c43108fdf044617f476392e106ee17fc4ae83fb1dc22554285941d1db650fc4a5541d916e22ec9b14ee186660eaa76dc95d07f6)) (q (ReplayFast.packedGroup 6 0x4a3e823928e9f3751b47cd53fba8da4fea913d46d244d4bf6a3692fc9fa351b47e8503ba8da40ea824d51320913f3e7e7904ea7fb51b49fe53239a6e4c8a987cd37261d4c2679a9308a06b544c81a53259e6a4c92946cf35251940c669b9030a0a334dc82852919a6e4a42945d46d2a264a2a898d46d2a2644c2894d46d2a2644a2ad4d51316b5569ea898b5c9fbb3f745bb55a586ea4ad4acf55a39d9239647cb54d38f42534aad0d299213a4aec4a5559f86f20ddc48854d38f461e54a6983aa9eaf3bd47ab8f94a277252434f913aa9ef53dc231559d8a1e144c9a3559ba42e3e1aaccc8891116086a967d347284a255402392ceab2f1f5c3ea89452172255284dd1df12be1c24381894b21362532acac01112c154fe4aa87392a7d564e10d82231c1639844b05591a53245b49e291071e9e4a72ac7c55f2779563638887032739562e4a3929d279d5626461895d07f64b1aa85c947270e542ca7a55878f2a1e642315425809a50927f9c0871fe54656194919526c5561694c82af2692435cac1c93312bd5606124957f865a3f62a51d4a3128d55f6042837f22e955ee3b8876f12c5430e76790c2aaf3188c84655779fbe14cc10d5575808e2512ab9c43d07ce11a2ab8c03903a555be177873b12a9514e0ef9452aadb25140c7894928c6250aab5cccf0eea3332ab4d3cb2036384c4b051bb87de46ea83ac9450a1241d2ab3c95520224f2c9aa873b26c555960c481911f2d40f639a934a9fb74cb482e94fd20953f661fd8462a903236c48a5499a9325202823cfdd208e2dec7ec8b6313662d927e7d46d1f9e2c0c5808fdb207953f667194fd19c93cd66cd90b51b313f767ee951396a2064c5a94fd996ea3f6281ed3fd2079525ea4b951312a93d567aa8f949e6f3cdc79a922aaac7145c9bf556183aa26140eb4e1981b2034c9a68e7f1c31557ea748956aabb32341778c8ea7ff3b347cb52dfa5be2532704d1751c124de293dd27b12bd40ee81d8ed727fd556e71a9190aab3250c172936c9de34e24778922aaaaf37f44b0555586ea4d02aa9c3f92aa30ccc231554f88ce2714234554d8fc24f54aa5c3f912a93bee77d8eff220d552690b924aa1a7434c4a65547a5de462a869d0d3278d5516a5693c2aa873af4803554186fe255a94cd1df253154fe2879362aa7b0dac1be934caa774b844ab51db86fe476aa9cc489200d54de35493bcaa1f0fd4a875535883a07a410f553387ea0fa484450a99eb2247c49090a8a9ef3adc23383ed29ed54c66e49310a8bf118c23284230832517aa97c47f2315526e4a6824f293554b6195842908c545261fc9148a5774d2415092baaa57342419c8d06aa5342ec9c24ff792aa0fe47fb551d901654744ab552783d24932a92cca11386327aa91cc8d05ea323a87dd3fd15d22b9c2d990faaa432ba42d88ae6aa3f2fb45fe551d8652546a95dd2bb1e2645a47c08f98aa37535440083aaaa332acc06e8ab4a1f72b3c9fd90fb156553f666789c7199943ee567894527f64ff455a8ae721f653f2a8bc1e700ee087aa8ac9570a62535aa89cc8d0e82323aa88c8630e7e4e82a87c3e91f2d54364a2805522d53de69018f7921a9542e08c916eaa13122c8c85485929a225c8ad94850d4e4f1aa83c8c523315416a7491ef270d540e84190f11f5a47ba76fc94d0d523b7aa7dcfdf29aa53eaa80d489129953fe6538cbca9fb16147f354fb8ba245d2a7cce6d12c153de7678f96a9eb45d44d38140a9e746744c59378a9e347bc9d554ef80e604448ce54eda9aa1ffc40094eba3b6255a85ec945217a45aaa74c36906f63e4aa73c8d911a25282a72c2a712bd4aee78992baa9c7189c30e8f98a9c31e54a6954df9fbe4e3aa6ed34d273d5066a0c88eca9b739ec8f754cf8b66533a747ce351d1e3e4aa6cc8d5122d535e4ab879329555356407880d128e534e1ba8956a9a318ac4a154cfa3a616aca66cfad1f29532e1ff9148a9931cf49a554c7928a01548b554c580ee02044b054c380ea01fc4b054c191aa2462a5fd0a521a952f68e99186a977202ca5cc32d12ad4a6694c895ea95b18fca5654b7928a00f49c294b59c0a075a8d3d42712a939ae7ef808b277540fe4ab903f1cd627048d354b39d064642a58cef91e863e52853cb6524822d8a7adcf5b214d52be6ac8d5b07160e4c7c94f7780aa3ddc0e654ad8c7a3e62916d22d128952ae39c9352a953202c4ab4e6b92ae4dd48e082e3207d38668d391c11c3239ac4b054a791aa245a81fc0d901a640fc9a654a38ff62024a5154a58ada250aa51c9471f2a4a742ab91bca943257c153894ca5af02f496b937aa93f10fc21b8f96a93b16cc2d58f94a937078492654998852255aa4bcc8d05ce323aa4acb9503d62e4aa49c8d911062462a48d0f1122d523e4a486a10c3a4efaa46cef31dda3e1a8e1d00923862532a45c2bd238552264a391ef26f14336866855f128d521e0c8818923d23ddc0e754858cda19a47cc54838a12145c4a189552903255c195917ca8ff15749c7547d8bbe3d7c9185093a1262552a3dc9550a5614cc4a189571ff301347fc547992be477c9f0518fa32e463ca3bd1df12bd51d64aa832b22c949de4ba819524ed38c67188e871f2551ce16a9066a8e315744a1546f87fe0ccc84c50c98abe15948648946a8db28cc9aa8a34a8d72f8c9358be4a8d3) (ReplayFast.packedGroup 6 0x5b2e8438224ad9342441bb938ea4a349447cb56c79972549465b56c5914e459c7a39202ad7f5afc4a650d386d20decb604f8b90523e2a7b2c94d1eca236486952ad929a236c95656c392ba0fec9cb907184b60752adec8d911aa56f483856c1a3de3e4c4a6810f2d7f23543819106ad7b0e241c28960ad77142c2868955216310040e65621ac4242c44a252efa5de4b4a915c05524562552b18d63124055ae6b5c894aa4574d54023921924555ae62c38f86ad6f011cb5ad21925c53f0e2188956a8133ec4a04543ba8762572946d28d1f853f767ee8b8cab4f3f745c54fcf9f9e569a904c25126f958860b089470bee05bc4a750b18bfe42c44a74f6b8ec23daaa82d505128d4aee94c92baa85f01bca174f739ee6588271ece3d24114ae695c8946ad3f011cb4f5685ad0a251ab3ed67d128d581eb038942ac5b58b44a2557daafa251aac7d58f129142f628490bca3b70a7c8ed548b8d96522a86bd29921ad4e8631393a0a9e753cc4a354478326511ab59d26b24995ac6353937cad5f221c48856ad91aa441ab32ccbd197e599465c56ab86ca0dbc9a656a9a4664e62b53c94512ba120c8db9192ad4b081c10796a3a4ce11a2b50c70323bd5a7e9aa8055229a2552b4ec8872d371e548605589929256248a1569989065a52b4bc887126624529e1c94b0dfa4f0a79fd3651e7e4d8ab4ad0eb25a55a4e4a2855f23ae558ab48d18f277d5a3e4a1856d0a1e4532b46c94b2d174eb44de93a8a7871a7c9e1568988024f52b43d687129d4e8644687372741437640b90dcad0f1a4483356858ada5a0e296938ead03063c4a1520faa46483c4ab567fa8c62552b3ec5ef0abe4e3ab3dd1771d5a086ab3cc7a113124b9c9745677a98a0882b3ad0eb097259ce9438918aa0720044a382932a0559c64a785fd2cdf253c37e93dc9ed73dac3ae8f99119a4ecab36cef9277959ae11e94670399477e4af91df20e559a64a7870927b954564ab87ff2a29599e0438220ac8f090c1249066a84350844a550aba78642ac9e254d192923fa405e94d126f558e6b1c8946a24f0e541cc894324ee07340ea943f1bfa01140d191272c8e47eab32ccb72a4a4c9ab31ccd920c2590ca9556219f32588478693c4acc3257c1cc82c520e5597e19b8960a24f250c17b9126acbb252ca56963aac8f251c4b090c52c8d596e1ca8960acb3575c91783aaacaf00748865655888e2582936c399275d3bde77b926ca24f251c4a1965300de01e486291d10072449ab29d64f26ed59469d889ef26cd593e4a1901b26da4f2c0228e1112c1556e71d955aaa5757a4a95964d9a1e4c3ab25c4172afd592619383aaa54b3bbc9524fe5821e3f92b23c10b26ed5916830930f1a1e590e949905f29fa334ab19c94b0dfa58cab20c483093d58fe1768f96ac7b0ccc1d6563b92961bf490b93c4a9031fdca405639a6ee26948ba56379cfe3e4ab1ac9b90d0158ce84e9217279158c61c9838b1ffa3e9c7c9562f929a23549e3506d8c5641b2a59ce85296558b62f7855d26fd3fe67fc8954ac5710a484b50c192ae1ce486055efabde2572b14d4e12629589e71a8f92ac4b0ccc1d5560bac162572b11cf7b1efe488aacbd59712b958867b98f091f314f0e9e18f4f27893b067618ec120f958564a385f52c29587e19c83aaa98324dca60561d928e45d48ce837d23dd586e8759396ac3320044a3561786560fe4235561590024e3ab09cae915ce54848e9894c9d1335a4ad4d28d1b493e967d28962a09b4134ad4552f87ca54ba746ce8d1d1245eab08d1c3277d583e17a8942ac1b30d43788c32ac170fe48c555fb972a199c5c9530f9a224c3c82895faac07580c6504ff78a12145c7fb8942ac1315847ca5607807600349e655fd89ba0eb2affd5ff2bae57f2b02d52922d5525e4448893292e3f644ae56038eae327ab00c8891126525c7ec895cabff0d8c1c383aeabfb3e4c1b683aaa92f223c1968956aa47548ca4b8942abf735b499255f996ca52b45b155f792be2354a5f52cb808e4b2aa04c94b1d363a74759844d03aa52dc22894ad281206da931d13d24c557d614895dea8d72f8c5f2946b0d562532af9cb951726199c0fb894cabe31a9c9df4fd984923f627c5cf791f16480aaf7c3fb27a957b614c92d8abd723049de55e99b56445c99d53a190ca22fc9d055e799421d4c64f55e592961a7c9e255e3a4961ae47c355e184920b82937c57724dd577e15082e0abbb020c4a18625217d576e1b8959f23de2304aea9216abb33fa42af90cd21925716ae2919cabaf0e3c1d655d5929a1a7c84255d38afe252aae8c95d0902462aae7c5c711e6441aae6c93912bd572e2d485af23ad57268fb94f7043d571e1ba9174ab8b0dc48f7546185222532937c58324de5182ae1c82f075557064a695bf8dfa1c0c4a595bd8906257a91ec41b247956ee21083ed08c556e62ae8946ab6f11942318421221556d63ec87df1dea3d5c8eb8f61122956c6ad8938eab673d848eb55b19eae46f2ad7d173043e393ca7b55ada5320b82ad5d0b508c5430e72990c2a09f10949ab4e07a3be0abc9ee53158f461e841d5502b808e41daad1c2252b46086a87dc3870761518ea318944a8db51b487d4f359e6a34dc81553299a6e4ca2a89d51328da4c52980d51328da4c02896d46d2a2644b2983d51328da4c1a823d0471c0d)))) (q (q (q (ReplayFast.packedGroup 6 0x5f04a6a90ccaf8324f42b289430abe15ac2aa8fe9122a244487586b901062574be096210b1245d48ce836706e25b044af976f129a4b4c97684832de95dbe4af810d2edd5db68fd976caf83257449e906727ba090c3479185031e089476497bf129a56fc96957bf92ba0784a8793d4ad83234ca6696c09d5f5cf47579372ab8b57148ba57bd831e0732bddd5bf2f73421c4a657b7a10e4fa2bdac94f02ca4e4abd9c7e1252e2552728ce4f1ca24932bd8c37f23895e760928e952f3a4042ba0c193277d3cd64af870d11925b92987d75b196232b46638cdb265e3fb49878f351a1e5b1cba057af87f6092423457ad8906401ab22d75b2c89487e045821eabf7433c4a44fdb8bea250439955c386725354ae15289a5123f6ab22ccd92c895936b26922f075559361c783acab4f3f3c9478fdd28d6483cbad8ba5261a2fc4601930522664c4c5bd8b73170e2e849858bef18024c7c98c8fbb1936383c8248b83173a414c5f68bfd264244ac7df8c9919623314ad393331f7a325c6568cc119ba3fb48238ca729fa32f4b2655a7a8d6569a7f0cfe11295411e7e78fdd251e5d6c907946b1f922e949868bf1180644cc989903716f62dcc5c38ba126162fbc600931f26323eec64d8caf198a4c0c8248b83173a414c5f68bfd264244ac7df8c991956330466e932f261e343c9498cd9197a329c64b8fbd2666569e99c933718164a54a34903522355d663909758a51f3f7494795a7129a411cafd8baaab4f3f74a4a928e9fbb3f3c7ee8b712b4e51a44a555a79f9e3f745b895a72a4748d45bd546ba8d62522907d20f12aa548c90f8956a51f2e9494757ab839a4364a8751cfa39e253abd4c65d26aa0732bd3c93d0d2241a2bd2c165129e1a3483457a3864a0cbc4b057a18326599c04389b721193f3e7e7979f965a5884595555d9292188c863551faeb62524a358bf5173a415c5f78c0121de44ac7df8c991e6a325c7de933322364ce482a951ea43f487caae8942af3b38e47c9579b92921a7cac75799a54e5b5abcbd4d50ffe52628dcc947017a46e2bcad7951291598e6608ca719ba32f47f69662af2b157c9bd5793abd24c42a5cc80b2972546ab56c94d0e1a5ab2bc8c3f921460ccc9cc84d707595e3e23f927aaf1b236448a578b9f1a3e249114f519e8e3d42bc4cf251e565522bc3d62123355e1604395af88520cb4ad7568f92861894b475783853a05941bb90ccaf033fac00c92faaeff0a640b28375219943766ac90dd1ab55df621495ecaef716e44a6576b8aca250c2b5855f0aaa3fa404190cd2ed64672bbcd1ef2eef12049cc577586e2020c8ce827523de47f49058423083206347cb83e5090e4e62bb9d057292a2e72a92ccb1198a331c65b952519555dc660090eeaa9325148eb9548a8930dd4a2455ed848a57b2744d051252235b4744576f822a47ec7c9976d890241cabb5c10f210a533491754a191b6234ca50576984365d9e10f8ed32ac95d8ebb191e8aecb15d48eb5763883a08847698ecf20f9544645f86312a215d8639c943caebf4dd476a8220ac1f1d04b07564d99ae334c830905f2c995d760d693b4add7251c40596eaaeb7342419c8d06a4e7253cadf93daa9cb53949395759a5324e72babd39505c21a3494c8732aeab0a6c14794d912995d4e7f4856524595d46976918aae9f1d3c7cc574d86723f62849c3f90852424a7e1c52d1f853e164888f85122d5d2e4a793dd2cde1c148035749922e27c448c57479d76086c7529176ae8b543c237910cae87145c9b15741994e4a4c6618cd6ae7f48cc9ea573dada259ec0ea573b929e24dc9fa5739848210d4234573788d2118c7378ebd12c207cc7cb5735927e2442b99c68f0e6538c68b58e3127094b2e9658944ae630ab41529144ae035c044a2572f8abe05b44a25559a86e5562b96c0171f2d5cae21a91e8ae53251c9dd903d25395c9e86d903ca29b4d540239575128618ac8a657259296440c4de9156ab2b250c8088e012b295c564a2815f2e2a4e7ab91c2af27b55c864af8ea3094249eab8fc94d0dfa1a7c92c8f8f27bd5c76808897727955c6e4698f38ae3358840b69066ae2f4a0c2139100ae2b251c1bb93791d0a0ec2b13c33306ee0eaa742ce951d0a589aa39d621048651caab0d1e92ac15c4e19483aaae231ccc9ee824305c15c3e4a591d1200e455c15b80e312c15c361c783b0ae1704949d557098482509a91dd23b048a109c8618468a0db41b44a45707809a42c2b82d347064e0cdc92b5703a5962512b80c04722d55bfea6a837506ee43844ab56fd82ba41aab6ad6d52481426e167824321364052a3bc2cf0486419c9ed89ed28ed55d62b6855f2aea250ab7dd62105a24f6ab7cd62105a24f72b7bcfdf0116021c4a394a52c29550e8619542ab733f7c04595b9271d5bd6adf8f86ade724fc3ff8914ade359444aa56ef8ad640f2a11d4230c6959562229654a4db041c0ab926caddb057c1d595d7245d5bae299938ea2e7022c8b956e98bde1ccab73c95d0802462aadbd5b72216272c23456e592be43544fa93d0adc743ac9bd56e1a6d2278c9d156df84924d1ab6ec00d00262582749ce831d255b6e3fd958aadb316044a556d7928a485c9b756d59f6a52b2b67cfdf2d9d5b4e49f9066aa8b55144a556d1848608f483356cf901e04cc9c756cd9272419c9fa8243129a) (ReplayFast.packedGroup 6 0x221c49e94811f2a250c0418691031e090cbc693772d521c6c2fe85890b2a524c934894b27861a7c8688f871e1223349448f9912aa1e54993526992ba253c3489469251a253449e9493110e24447f485650aaa157c5818fc91f3a30cc2b594811f2a2eac4a18083031e090cbc693772d5217f46b38589156a166456685eb0b2a165c349868b2232120c944895524d21e5478756a992ba253c49e8691239e4f7438086930d16090c4439481128656fcb83895523ae5974488974929263fd49439073070e25543ca88b71f5a559c7858e3926aa3e4c9b68e7f25a55976adf96949feb5d2437093beaf1b15ac2aa8887129e24f4946894d29023e547ce856512865354ad2978d21d61ae445f8ff52cba252c0eb86fd2cde485c02693551f0e165c4aa92ed1e965aa4b28528d85263a927b5d09d0cc13fd64ae848325a53e764a7893d12be3e744a693f50e06165c2ca8ff520293e761498ea49f9325742b28943129e3a9449e91e5202a020c2af8fe927ba165c2ca8ff51f924ddc2b58555110e0a4c4a694811f2a063c2fe85891f3a252caf2869f1f0e4bb47a38f4b251225543ca965126d248cc9cc90eb2926433c7848f6a9e23253434f93df2e3e3c447b55289928601348d183b126da0bac8fd4f9da23215ac2aa8ea5110e253c49e91e5202a1a3c149894d29023e54619856512861a440c78bab27ba17f46b38589156a1664566868b0bd617ec2ca85972136157c58189bd28d25c1c4aa87952d2a2444a4992691e1f3c2c919918a9e174c9c4aa96511e7e1d3c3a587510efe1dec7cc89631e163c3c2db8f9ca64f3db47ba8f3ea4d332dc4aa95e718d22fd45bd93fb20865e7c7e78b872f964c34be38c0316da2e0c5d1930b2f92300498f93191f765f0c6578cc5129e24f49348dd92e9243449df88d50dde3034376925b15d243bc5ca8f9b22562e748208fbf20a640d4ad397c52fa2446c6558bfd252a330499c933519ba4ccc9958fbd264e5f3c6538cbd19b2590c94490611d925f34b9e9051252235b46b4928d1b924c42946d28d222e56a27e4cea5129e24f48f2901505261a449ee85890b3215ac2aa8887129a52047ca85651286063c2ca859721365354ad2978d0d7222fc7e495e32cba3d2c0eb804d12aa22dcb284fc9a1d65b0a7fac56b0aaa3a94443893d05262534a408f951f5a15944a180830abe3fa44af8ff511aa535448c937721d61ae4b5f8fe526e60bac17c89550f2a3cfc9b488a91e8a3d2c9e94ea59d4a5e0c7528165219a3f24752925720b6257c153894d055e252c34f929902ca15944a1855f0ad615547f480832ed646748a393df210a23bca738f952156485c7d68f11224248bc7a08f811e9638e47cc93bf03263dd47b691a320224d549d84fc99d4a495c82d895f054e2534157894b0d3e221c94c81650ad61554a408f952156485c7d691211f0243344a6855f1fd253541b895a52f1a22fc7cc90c91e2246747f293dea0b7221c75281651266416c4a688d524fe433282dcea5110e059492b82a1219a252c49992990ad61554ad2927f0d7252847ca92172a3d50a69bc810d28513a9692b894f23ca15944a1855f1fd224f4b7c90150d1e020c866919d230a544cad2827521d61ae445f894d2ed64f7c83d8ea527a9544e121818f0449413697692d2aa3f23247c35257a4ae2572907d20f2a3d59969079664af3f5e7c826546ba8d65e7c9079512a60351acbcf9300a25b5e7c8965307af3e4c1abadd75b20b54106bcf90409f6f483c7db5327a41e4c9a991d75b26453ee69078fb8a0635d6c818528baf3e4a2a898d46b2f3e44c2989d20f262544a6bcf946b22514a56a359294a51f4a3ca358fc8a60b51ac9479304afa351ac5f657cfa41e325abe6d75b1a193f767ee8ba49f9f3f3c5b957cb9fba2e9abe4d46b17dd5f1ea358bf0af8b483c64c57c3a41e326a764d75b1a1d5cf6bad8d10af833f3c5b85065a1d64efa92bd257127a41949c95257a1923fa42af925706ee45d47578165129e58849b897c10aca250cb9e8ec9031e59bc834901728e6252c8c295bf25ee10b4ad192e52e955cf67f4855f06ee45d40b296212d0d3abe0b2894f0d1e41a2764c18f129a09fc25d821ca4af5f042b289430abe3fa492b888729aa45d49b88165129e59d4834901728e61a3c0c7822504fe2534adf92d2adeb579ca7f55db9cba401a92bd287110e2452bb6c95f06e25db4917577b95d25174bbd510d88de0fcc176842d032e44328d1c9431c72468abdac03903ad5f06be097832f6a24f44ae90c92f820ddcbda85651286157c7f491e122ea4dc40b1815720d2405ca3996870d1e4614216841b031e089470b96cd12be495c4a681e1210e5dbca87847f08e2127ab66d6872cd25b3497b894aaf835ed444397c102ca576ca6a90ccabb724f42b289430abe15ac2aa8fe9122a244487586b9010625748ba919d06ce0dc4b60976f12be4b4c4a692ed09061204adf894b2bb63e1abe0d7b5110e24f42b289430abe15ac2aa8fe92f8253543fb8f952dea58840b1815720d2405ca39868f01064dc44ae8083127a5a1c0c782251c2e086c7648fad1d5e495cbdf894ca4af59bcadf894b20fa41ccbd58e711cc6495abdfc21b044a3b240f097bf2a1e5cf476081d49d5f086c1128ec9127a5a1c8e79669129a252c8f781e125ee543c75796ccadeb)) (q (ReplayFast.packedGroup 6 0x5884bf390a308ca25541d1851723ae5a2c7e4864f27855f9e26e845507655db60c992672bf611944a583a32d15390e4a789371c860fec1b894d51286020cb2e928912263e5494388d91f5a5db4bf38fe51c7638d410d9283044a468c211895523ae4f8c809943f12961a7c90b93df1f0e0794976927aa7c756fc37e907d21864f8a721c94f126e0fec7215785a3fa47dc76994349c87390c4a791e506e253544a180832f0a597494489131f2a4a1c46c8fad245e3f94bf3821b250608948d1919f084639844aa901d23ae0bf47e982c9287e404e4aa9013274241ec9ef86a7251b4d3c9468f98afcf064c93395fb08ca252c1d0968a9feb09047fa57e59cfe4e62bf1c9bf27513fd62af894d1d4a495c2aa856b129e5f5449b893f0aca3fa4ae490c91fe94e963fb89131eba48c27fac3fb129a4dc47fa93a4afc34e6473f901aa8f33d348ee4eb59ca2442c7598eb526e55f6e01c97daafbb250c21a844509b22584b27939900723ac493e4ff582c6057c4d49621020e044444789431fea5f748d884ab04fe244c3fb8f952d46089c21197df214611944aa83a323ae51e4a1f927d1296485cbeb5479929e1a349ed851728f2477424195d2afbf134c22a83b2ad47084cb5157dd82c626a408381112ede250cb488445088e10f4933896120360bdc73f9087273240641134ff5929e250c8f282bf04ea4f6c1fd868d031e089c20c842324fa00e44b09147888a0c9c232527d83ae40449308e57064e49f29d2d371021a041c088888f128645d4b2c955529aa48bc19c8333066e0c9c1d089131f5a12044aa92871f2a5db49d48f5d057e4e944b0873b24ce406aae4c94f2faa24dc49f92571d4a15944a1855f1fd2020c9b895c9228e3fd44df84ab04fe087c9058423031a499c82d943508ca11fcb46c3a327c13fd6bc78275043e482c20c8423031a499c82d943508ca11fc1d193a8a28f3fa42af85651286020c9b8810d2bb24334b2c8481071e535448992872f1e4ea413a8455043d572604190b52cba0f9475557d5a4ae253c2af85651fd25d2494397d511aa5724121909b28e6419c80a85fd2b7e1bf483e907308b60e64b2c8447088a250c041824724ce4dc471c810b1e62555c808574187f6253cb1090172cde479437095bf12965a44ba09073086a0e8c24f9147287d5726bea95c92dfe433483490170cf23fd2ae4cfe90abe15944a1808326e25d24bea88d5250e495c752894f2b924334b10816302ae405cb3791e52b7e41f42228447087a499c10d82250846385c88590c32b46258472d93e31bf64042ae4c0832b3e42d4b2e95c9211a115c1d090d12d195f6e0eb8e0120215a4623283a327595f668e8914eafab2534bea9749250e253c2b289430abe3fa40419371021a5f6484d94732eda4332becc3fb0aca250c041894d2faa5d2494392570aaa15ac752894f2cba2444acf87f7219a3e54b10815f20d2405c8f2978f2e0a19e4bec97d70afe160c4a584832d215f664a1818f03995f5e026935512aa475c8ee578faf1e108c7ce578fa0b63a84bc757d5ae92495c2aa856b1246234c80b8f951f5a576292bc95d24ae5f4e87597d2a6e34dc48ce57d387f64fba82dd0872ed60634905537193524dc2890c8bf0d7243ac7528565128642d444788f723fa47dc041821b032e44844a6870328b544860f49087286a11a475e9398a4af253c4af89370ad61554ba488d511a625347ca8fad24ae51ccaec525792be253c49b85651286495cacf912107f6416a890c94f126e252c384901721995c162af8fe921925e948ba51479d5a118a8a7c1d512ea453a82dcea50aaa15ac4a7895f126e5d242b2894311aa25344698f950abe495cacf905b1f5a4a1c7f48083293643349b8815720d204448f791470d1a19e49df818f24d6075492681a3040a5c142315147810625349f784752ed612248c5576ba10e3e5c20c821ea0b7257c4a7893723ca405c8665257a16a223c041818f0435578e083919ca09b4d241539144a41f2fd49fd90432f3e3f3c5c397cb16da2e0c5d190592f8e300c947911f263a4c4c4a68c3528ba525498c8f9b1f764104be190351c1e483a998d333266230cc99a94951e1f446c94a5269848a56aab54d09d21555e36122965cae3b5c744a1565da16a223c23492670106086a7cec19704353a96752829f1d4a0a647ce528991b61fdc4894f0b9296485c4668f86a51b1d3cb284f9d910e3a942b289430ad615544a7893d1f3a58840af901728e65a1c149818f129a52047ca895d2c4256fcb83895523ae4a347e49355268d3f264aa91dd1e9a5942946d23323153e764a7893d110e15942af856b0aaa3fa47ce928d129a52047ca8fc90d1e419c80a85970b2a17f42fd85eb12ba56fc78597490dc25d044a1808325113c2e4ae83fb2c354a2649e88872b3e2444a498ff525124dda7e4c56b0aaa221c4a7893d251a2534a408f951f3a15944a1855f1fd2020c7e49067202a165c2ca85fd0bf617ac0c78f0b2cba2572785c94f127a221cacf891129263fd49bb895d25131bfcadf928912aa1e54785923323153f262b28943010615ac2aa8887129e24f4946894d29023e547ce8fc90abe3fa41218691031e5e349bb96a90b32165c2ca85890e3649a48758f0f209a578a787c95d09065a52934c94f1fd215942aa855f1f923e74946894d0ad6) (ReplayFast.packedGroup 6 0x50fc4a593c31e12434437e869f242e49047b68f8703ae3d2c28d9650a24f108c20c894d2512253c938895f2c9a25548eb8f9512265354893943f2ace252c9e1846521a21bf434f92171e26490419c91251e163e1c28d8f4b264e5944319942327e5449e4aa91d71f2a449c4af556788aa0eaa893c9550a2e25344a7912708ca0ce4ab3894b1d8a1bf434f921726ce3d2c7c355678906462a893c455075540ce4a69289129e49c44af893f2c9a25548eb8943010611a41109587086a40cc46c928d224e3ec4a1f910b1296396c8688f6d2acd40ce4a7894d24e2257c234844708c60cdc49f964d12aa561c4a1808304424a247ca9147122653549bb8e3d206655a48d1873b0a2e3cfc93e8ec592964f0c32590d0ac9b250c04190a30666554cb26971d1d8a10f4211972ca92715ac2aa97d3052625347d492891f2a3a942b28943129e49c44af96a5228e020c2af8fe92e922444acf9493250e1ffcb6e8955251a475cba091a326ee38f48198419084650fc4a58f0921a21bf434f966f242e3dd47b685951f0e3d2c9d85033a28e118c2348221066e111c96456dd9286020c85195531dc25c74223842302c6055cb6e910a9f535f4c75285651286253c149894d24e2257cb529147010642d444688832b5611a411083371f52055c1d1903311e2398c7f485652ad2253c4a6927112be250c93e894b2bb21bf434f945b278e3ac40f7939912c24bb401c954503ad4a364aa8f9523ae4a32819d2712e92405c94395bf23bd3ea6752894f2fa60a4c4a6927112be42d4234856512865a94041822126ae338caa98cb712aa56ac441888d228e4464831925b17ea4a3c6198bab18d237642af8b030ad615546e493111f5224fc4788d67224e513c93e894b1816576486895f90dfa44bc5bd944b2f8257549898b871f322b9cbe5960327fa4c3481b90432f8e40ccbcf8c0316da447c5c1931917463eec98597c32f9232bc6008cc521de336c895932f1f7e54acbe29224abb3253c4a590d10dfa427432c95e50b124f6a893cf951e12120c8c5528da51a25527d4c94f24e2257c21a8955066e0ce42af856b0aaa15947f49749250e236c7ca91d71e123ea424190730742449c946c517251a57c630e95f09f53398c4aa894f0aca3fa48f284d927ba165416295690e764da43a78f991f52442c75893969e13252c9e190d10d3e3c247858f98a4e324dc46a9748afa725741fd97d3048a5f4c0b292712fa605942b289432bb243ac35c88bf2242257c874894b2eea57844a686fd1eca5ddcb0d914f25da5512bbbc94b129a1bf42af856b1fd2432484e93712baa42aaaf0c165054e5782bbac95f2eea5ddc4a65121abb21ae4be98165224224dc2b289430abe15ac2aa8fe9010643349b8836706e25b0493f55d99d4a5f4c0b28565128615acaec895f2f1a43a44a59085129a4a2437e869f242e3e1c9769252a10b257cbe98165054e0b82aecd7d302ca15ac2aa89372e922354469894d1f2a3eb4aec57d3afa62572bbbcfe90abe15944a1808326e215acbbb939925da120cadf894b210a566a7fac44726895ddebbb95d8afa75f4c7fa4e7388fe4e62bbacfe90abe15944a1808326e2576486697751ce612041c7978f2ef24f842299784af3b4dc40ab8163135208e44dd82092d1a5f9422d844512c2406cbce83b29e17252c37e8f0aafab2acc2c18ab49feb09047fa568dad1a11aa7facff5129e5f5449b92570aaa15ac75285651286157c7f495c9111e0fec9448f951f5a5a8cb10815f02c6055c8a390c926e238e48cf91a32fda258470897e52022120cae957edac423e54bf6894b2786485c0d397d703ad5fb6223848305865fb28cfc193218e252c93ec48323154f8e8a3894312c2111c234841908464f8c93e51a38072073271cd621129e0fec4a1868d27b649cc8f286fd2fda499cbf684471296451c0ab81631f5a250cbf2896123a23cc601c81d8afcb044c0858e111f265f949e5579da73239fc8fd979d1bfa3cc2946c95527424a32b51c56b0aaa3fd4ae4888f25123e547d68ea5129e0fecbea893724ae15944a1855f1fd2020cb5195d9219a4dc4a6a837506e248bc4898fe5020a38ec71c810b23464a1c46c901112aa475c8cf97dd0832108c1028fd327ce4074a1f924127853f4e93d847f1f2d40760e193e6afbb118c2348337064e111c01c8960a33f250c4a783fb2d46468c4aa8e392022146c8cf873b1c764794bee84190846081480e82fd1fa6404ca1f93c32482453a809c955129e4e84809846506720e849b4968b1e9658ca809c94f23ca111c88582c9033a4f9abeed19f2346118c1138469066e398426c97dd27323ac480955c99fea253cbea893f126e495c2aa856b1d4a157c2b289431fd2572404193711c864334bf397eb12aa0fec0af9621128659749448f952fd2475c9ae91dd0a36145c0c781cca6bb020c2bf85831296120cbf6926726ba4e9abf6d68d08c94e9e041843d24ce4b94ad193a6a3ef47dc89f57eba1465f7caa957e9899e462a7e4c9550a2e197c7e4576d9f7a5f3abf3c94f126e5f9c1fd815702c6250c04196912eda1114223821b044a108c70b910b12c2003401c9010afcf5884721894f126e24fc8f293db07f6055c0b1815f2c42250c041965d25123e54bb6821b250608942118e172fce49f49f1d43f2ba7574cbeb57e782be))) (q (q (ReplayFast.packedGroup 6 0x157cb829513127a257c1ba96cd2c42165c2ca85892c724ddc71e964b06720cbc19297e512961bf434f90152baa57947c38f951e8e3d2c7d6936726d222b44318f1105ea3fec7f29373282643ac409881112215f9624181d52ba25f948e8564b86ea0eaab66c95f2cde49f44a5551392ae10a4abf55afae0a253cb34893d0d1e405487b870312be252c1fd927caf4b24dc884566987f65f4cab48956ae0b25344a7856512865f4c4ab80850abe3fa41ba96392c425c1449b906b28e659a44a597a5052656bc8c29513085e07f4b6657a5a8e6449cbd283fb2b76592c9f15705929a15944a197d312ae02147f4855f06ea58e44a7895f2e0a471408695b728e624fc19683b323f626ec8c055b7929a250c1ba91c512be0214b1c9621129e56dcad7893d2d0e41aca89818f04fe5efaadbc94d12860dd48e2810d02220214b1c815702c6253c89395bb07f60cb4adb935708ca451c7518447227a2584346949307665f7c80c91fb1d6a5f82b82c2931299449e49e8eaea0673ac49b657838916462aafbc95f126a57dabe9d7d32f0640ca784c24320cd53360c681e124155dee4a691ef2ef55ed68fd83b2a307020c8c1562782be589aa14c445064e11aaa2cc94325f63fac007801512c150be7dc8cc32cca3374a175781af02250a81dc94327fa40ec5748ae71fd60424a2c566392aa54946d59117267632b49879663285150be7f69644a8f327b49ed513d9286451c232913d088e51e4862942f2f695dee96f8e5927d1530657394c12ef65332a14d44f1f2940ce81997d30aca250ca148f090106109c8c14f0992ba253cbe98f0912be24dca148fe9224e253cbe983771e12257c49b94292e0a3a942b289430abe15ac2aa8fe92876118c19b83272a3e2534b9d88d52c4217f4a0e8e0926f238f426490eb1e723e54bec964caa3f0ddc4a789372a3e252cb349621283a132487584712e365222a8fd14f034606a4a8f815723a243140889370aa3f45d49bc8107218950eea1497d306ee253c784895f126e15944a1855f0ad615547f4841f082a4f8c4a596690e1258842c485fd23c24de4a1d894d2baa1a7ca8f8f94a8770ddc71e8415083e12fc1d58327285e50ec00f801d224950a614f97d29e133c24819c3fb12b947de7298e5524993c26be985651e12250c14f84270106460a7cec0831f3a47da8c1c24123053c26be983771e1240cca1497050c46240c9df542992ba3c24be9894f1fd250a489390332d4a5f4c481927d1ec950a6b52894d20663c24be983771d4a15944a18fe9285211a421a913d278a5a44b2b90eb2e55595e4a784c9283a59bc4a5943f2cae0732b48c94f23c259bc9ee894b2b7e50fcab8c46f093d5cae237972b1ec94f16be989032d4a40cc93e8f64a8532534be9894f0aca250c20f841527c6252c37e94292cde16249e29241229d50a62b289432fa6107c20a93e312063d929f1d277287d5a9612096a512b95de622382bf26895a9675297d320663c242b2855f1fd25a940c99779228e12941bb8943099211a4231846f08e210d422383372e56252c9f1942902ae50bcab890c4a85312941bb894f285252242fe893f074a12049ee966923bd4f8e9b8810728f15de625f93eead4b451c2528377129e250c83284c9083e10549df89032d4a5de44a5962102c6405cb3491e527c65a42819cf092fa60ddc752894f0abe15947f490332e0a1a348648937127e47849b8917512ba4f6c8f295a7129a1a7c93984272d1a468cbce845b071e0eca8d1c427129e4e6423184b907465a82ad3c95d06ee1294bb78471084e1322819cf092fa63a942b289430abe3fa4819894d0d3e09044ae894b2b4e11bc25f972ba29e5cac23455a79296120c9cb5033a066569abbcc37722ea4de40839779285e468c8885033897e40ca893c20d23c2591a819c3770482250c2348463066e4f8c0419174a7c7250c89e8447228e055c0419478ab4f12941bb84270991468e00f801d03a551e69b897db02222582b8dcfad2e363e52784c29f2fa53d964a793bf0c5a25342b5855512961bf47b2908f1e12236c9e3867327b616247c0cf871f025792784cf091f29508646d8f38afa75f4c4ae90eb07f64fbabc9d79324b53f262149356a08f3efcbe25569865a58aab38c94f127e59c2b6ec7e10f2620e2b69c5fd2da55a964ae84832c35598e4aa8cb72bce598abe9c95d2fa60a64b5254c195d23f9457356a584825a92a49c94f127e43b2b2dc3992cb55a96b52888f29264a24be982930ad615547ca894f2982257c1fd927d2c9b252cb26862d21a159364a58f090dfa1a7c7b255e98ffe5cd2a49d7d305262532addc32d2b755f6ebed89429f53414cbe856a587f65a92a20c94d0dfa5102b52c94f2fa60a4c4a6927112be4464752906324b62fd461985651286020c5d58c691bb2157c581856b0aaa3fa48a396a51f524a247ca97d5292624fc6b38dc9262257a4b2696211352057c0b18157024e5b745668ae712aa32dc9fd8f9b23ae579c82190412f3e55a420c81ff084610a45c98ce3208e145c7e491dd27b649cc2bf858323ca5082ab4c9552bce475c65b914722322eac634894308d20884ac384472ad21ceca3c91a32b4e4f8c0f78b94a8f3255428b94792dc159364a7893f052625349448f95128649c44af96a52c9a25548eb90330832108c89388d9251a) (ReplayFast.packedGroup 6 0x4656045977e9ddf3bbc77993deaa2b255c4479514a503333498754bfabd2255a952c95f254a52fa76ed3391e6b2e747d48bfcabab020c8c256f5ac8a5bd47ca53b381065562bf2c4a92a4d55660c780472f7a5d1c0eb57bd808e5ef2b66d62102ba4f72aadc1cf13620742a26c42f083a47a281ac95526ce40d49d15513839e07340c891e8a9234efc96286e12921476e1f483f51c2b5594b65503593b6583c9b6530790be4a4e3a79366aa573d2c49854118e2a40a4a088716a0a753543ff96390116255a7dec95f214a48fabe7c94f0e124f727dfc1f51f2d5dce01e81a9039d48fe4af920327a6234c4648f94a35f25748d791eeaec3255c2ad9760a2ff1ffc8bf56b9a4d64efaaf3c945007a4e0470281ceab8f43c4ad78f94a987111c22294c29f23253c49f8f90ae433a6cb904f919f22571cbb4894502be3fa44ae97d308e24b74b8a4f91ab8e253c49b895f1f22579a7f0c36721f54dae3cb936aaef3020ca664f91aed225144ae815f2aaa255c7f483fb27aa494c916927d2e0257448b5939f21d64bb44aa894b12864d5401e8053038e070c0e597b12742277c2ad8573228e3e44bbc894d2b7e1a7c7f096b911064a247ca5779a5d625840ee97789f23255c4a18739111e14c434693890d023c5c7b58f8f1f22244cae1923e9ed74d3c7b555e7929e24dc4af895d2ed225140af8fe907f64f5493e970121d6252c4a189df21a25da44a2894f126e257c4ae83fb1fd2057cb8089430ae6156c4ef92dd160649f4605894b245a25549ea90eb16f637246ec906324b64c44aaa8ce312ae44646b38c69159e253461a945d2bce3e54bb98bab292a3efabe2d26103a93efe9fe90432f3e3f3c5c397cb261a5f1c982912f262632dc5d0930b2f92301488f93191f765f0c7078bf5277e3004877912b1f7e5f14b3197cf1f7a4ccc99c8bfd2fa2414c5ce8b8316da41245b290410d9a2ad47cd577392ae223c29893a4abcf2dec4a7895d2ed225140af92dd16062534a2e93fd20865e7c7e78b87186a24dc4af83fb2ba23fa49cf97b12e02250c2b9855b22d6014c01e927d1816252c91689551b923764831925b2622555467189572232359c6348acf2bce161c55a8f9b208241245c18ba32ee65f241209495228e2fd49fe90432f3e3e6c820904917062e7465b8fcf170e5f2c5d190592f8e4c148979313206e301488f93191f765f0c6578cc526063004877912b1f7e5f14655966319825f3c66e8fbd265e4ccca95933925262ff466b97d1199a415488d9307206a40bc5b28b631c2a069c4b057b182be0e64065922f07613abe0ce927a9e1f40d47879334a24f5e7c821904516064b26a908f9aad6b2514b8096b522d5591e9498ec8ae0b0fec93e55c7ab8e43acbe955c7929e24dcae3895eacd3410481a55c7aed225140af895d1fd20fec93e97011296250c4ef95fb05262532be9c95d07f64f52a6ed4dd12895da64ae97690aca250cbe98957010a157c7f495c705325da6bb496692e0a253c8f2856512865f4c4ab80850abe3fa49ee901521365be42fe868f0d22063cb2382211cc2255c4a18085031e5f6c1ba92c912ae0dd41d552c9865e4b22b23d7d30852255a964c32525915da6b34893d129d5aceb59894caeff5884bbf55c782ca571abbfc37522e946ae46c91aaae0b5c14be9977f12ad55f626b9398ac774904b1d55af91a6245ab82d7d312ae5c142b289432b5e10c414f9182ab5f56bcb82957d2fa6255c4a797690bfa4544abf893f2c8d5da62b289432fa6255c2af8fe92ed20a7c893576992ae0dfc4a78943010a55fc196824323025da4b108eaf27b64aa437e894d052e5dbcbd85769aaaa255aabed7052fa610944ab5151a2a2253a893c94f224e55f2ad7d7d32e0a15942af8fe92b5e090c4ab976912be476c757c94f2c4251e483557699296120c1fd9252ab5f255c1bf894f12860214ad797691d5e257ca8991518bfa4542757c94f0d1e24e475790152c725132bb4c29f031e4b82a89c94312ae252c24195af06fe253c042893d2a264e5c1f497691d5e0cb4aad576986fe0a7c21897690991544e4a7893d010a130c25f957d230a41aaad7c3fb209d5c161209704ada75b4c4a757a5af4a253aaadc94b09064ddcaad9658ae0b253c7f485650aaa15ac2af97d32e0a56bca89893d1286255c04283752d9a5cec38188d52c42165c2ca85890bfa17ec2f590152c724ddc348818f2ab25f949d995d51f2a232479a92231e8a22ac4549366a76715944a197d312ae02144a7893d202a1a441ba832d2765594e20e842f287d4b264a1818f010a4ddc71e92c92ca60c3c11053b39296250c0c7975f2d5a0fec9f156ad92ae10bc17991c0afcb23541ba97e50d3e5ab4aea85b71f2a0ec44648ffd25f21b6c9d98edd25015f961ba8e3d1286063c042894b09064bdcaad9659065e0c94bf2923307ea4654aed82f50442514cb2756cdafa6255c4a79513127a5b34348949320d60cb41ba83aaad9b257cbe9895706ea3fa42b297052b5e544c4a18085031e55644aa96cd2ce21e843f0894b090649f472e8ecb074a5d7a72ed233129655644a197ab26aa543c0e09363200e0bd472e93caad9b0fecb6652c99c7a4b22aedc94b1286063c20e830f1f2e47a4aed93caaebf255c20e975ead9b3fa42b289432fa6255c042818f2ab225544a785550ad6)) (q (ReplayFast.packedGroup 6 0x5edc4a64e978bea20e2a82ce771f5e4724a82950b1d2e3a544a696a124253b7e7d7895d07ea221c4ab808b216a24f44a4838b1e8a0ec47ca882b2da24b9c90f8eab2aca3b7c4a68ed32d41534ea698948a5c753247ca92d11f321ab49be5493a9262552a69d09f04824b9a9efc85f1f31484e4a6910724261a9cba7d74f1f295ad6443837512ad5c960e481c525cd4bbe4aa92ef2e4a022c4ab87952e7e5ad2b92d2ef21d65c949ef8241128a25740a0917529a65c0c9ea9325273e45acb9f894307d20fd40e28e4125c644f4112960f1c2e514c9b997a31d0a0ed2977d72527be257449e894925de3f7c045808329ae255c4a187950e72544489e921d250245ac1d896b526aa4e4c919885f27aa11c448c8f8d25a23e649c48f19277d4bbeb9293df0482251449e814122ea534cb819325273e45ac4a18e4100a644f48a1930d92ba086c11292e1083a10bc70b89112a36173c19297a324c239840ed930d2a1e5a1c0ea5725ae4a43ac97794e1273e5cfcb5a895729d238d4bef5725927a56929efc24112ba42d49738887110a255c045921f2fbe38ec8ba916b038a4f5487591429c7706444a4837b22d607140dd954729d247bc7f28e351c76253488a907b27be4f6434f88d52e4a257a7c4c94925ba4df27bdc9490d4e253496f96b308ea421ab50d5bf2d413bc64ab895512925c048b5894326aa44f439c917526ca3f7c90e8ef11ef63e22992d32512894fce40296eea84749ac4a64f0b8dc22532789d4d529da58929e0c94b295a38144b080d71c8e46249e0556788c2460ab28c2411cc611a41f383f128a53db60ee82bf2d654a3637093bca9d7221ca7592e6a223277c9de54eba28653aabcec69f2779468ea6a84c1122150f64ab8949219645d43518fdf01064864a1e54d78106250c7ef94ed29ad3e267c492d09d7f090475f4e93a5a63a4c1d854ab92ae14c4a55568d8dfa4f6aad3c8050ace40f2864c95d0906462ab95c1bf2e8d595e761967aad235d449e44e739ce63e5a90ad5d1242943d649b90f4a78b4f5475c92d29ecb3cfca1e56a583264222a1dce9f287544968c58e8307615a26b44895ca9e32534244848b210e53c29b8c23d21d15226752895eae3752ac4a154b38486426c88494b2ac9b5adc4ab553faa7e255abecc2412e2d3ce6833951fa83a1322831d5bf12b95e4ebc99062a4b7496c8315039a072418a75ac4651d6a118a7fac23903ba3fd2a1dc4192111488693092209d4b235438190d4afc311ac4dd8464a903220ca404eb58846442abefc3750116050289ec95710164302972d2e51285440685a888725064402ba2c219085252a48ba4ef19de250f29d4d4d50742246c94393a8ab5b5ba4ad690f2aaaf07540e68e672aad52cea5992deaf972e84be54fcf96da3f3a9c9ce85273d5e7e46c89129f7f00dc4b055f3972a2e4caf98fbeaf9356fc80a57c7a35e2532b32c94f0bea4f72872d0670e664a64be64ec79d8e439483e4fb99f725992be1c50b26fd5e4ebc9895e9d934a1c9d5530d847a5f3282cc32b08d95f360ae82e0a1fb041c15c9186afc7257c88597e321f94c9601e916aa1db253c34690eca613517c8c554559fde442c7de56f3a16a10a4b798956a9b74674a6d9638a93f527c4b0844128a94ca6843920aaeb75d6c9945323a6464c22818d0312649417682e97ccaf975f2c82c4fdd9fba4c32b9ed7cb26193f3e7e78b88a0933f3c5c357c1af822e1a820d04120914186830973ca0bf417c7644fc19f825f0a82cd0592f8d4c3698697c6a0af415cbe4530ba6165f22822d0452f3d502674c9408ae6f42ccb9b5053a0a6251aac8d59112995e46bc8895cae235c449c95715ae2a251aaded2ed2b795dfe2f7977eaf630354bd853a5a74a255ab93cf252e4d3a7674e9744a5fb4bf44a750d3a1a6253abdfd2a11291578eaf18946af075e0c4ae527da4fa2572934c88724d157c6af88948ab6f43ac96957899e5a5e22b77c7df2ddd550e74c9542ad771424b5d524fa16a493a8e2d6210c0553f612186969fdb53541c050dfa1d6437a76bced7128946ee21191baa7d74fac4a65281a502251aa88c8852a215ea612197a8ad175a2c4af526d858249b2b9fd0eb2e7d5b86b708954adf34794b7c552faa5e257280fd0eb203d5abe40596aea5fb1bf480a52778d221a3c12193552d760734889894301065d1abd5ce6d23a146562f7919512ad515621c8f96a1a717bc9ee57d1998a549465c5055a0aa5f42a79c08b29e6434c8ba4f11a8663e64788933aa65f4cbcb9e4fbb9f765f0ab6ad3c924965b54a2a55a38116086c21795a2a1b34364bd5950f24ed3b5e92589e7233554e64a591e92a723e5abeacab3156a5f542bb8f94a44f489c76b92fcaa13036ca8454c98fb65322981d3031fda53f466d4e8988962582996c0f122055bd68fc96f4a98f251405f94c6a1eb43d44a756439f7259946618cd919a6590c9968ec92f9a3a22a09d0f5129d53263fe94c89ff717d4400852b0bbd3b7676e93329e2355ac987564b910622347cc4e5d929e1a3480a50738d1a5bf29f5c2930222079c9f55281a6f226249bb51bb832e46eaaf1c1552bc53a2e6718e8b25013c3e8208f0ea0a7414c4884fd791b6245a816d02d1fae41cab38c4ad25bd410e821979ea9274e8c4ed9366a68b08ec9a2564f910e57a2aedcf5d1f29) (ReplayFast.packedGroup 6 0x538290fd21f07f6257290fc94912ba549cbb589552c52487c49e94672f56219c431885f27de462c93e91a325da122cb5a91a51286020c9d991750bde5b428d2c95f12925da449e850b227a45d494090bf0c424b448ad88d1234a5f1c48c56b581165dfcb6896b4af575dac4ae9527243e24f412097ab1286567cb3ac083276645d434895acaa4f43ac9ea57abaed62554285893d12ba58a490f824112925da4a3396b512ae44f4acf908122ea382494087e100fa57741d58e3d07625eac0ea56b581165dfc10d90e50d22594a90fc949127a221c4ab808b2efe5b44a7092e721ca0fa4a3388a72d325a54976921ea9c32524bb496d125ce437c9ea576baed653844ae576b92ba0fecbb5572bae56075abb5d76b128a25744a489552d6a58a4a9380bd128654447f4893d27aa462c875967523465c94b3890df2dc64ef478686a30d4a1a7cb5e8481224a257c3ed90a50e12456c91f56bd929a251405e8943017e25248b792df23de3ebc84d93ab22f254eca5b81dd03ce0ec402996bcace325244ae894512aa58a4a938fe9017a250c9ea972521d6462cbb580bf127a252c24596712a1645bab92c6252dc559c693e895f127a4f54b3a90eb1fd2247448888d50482568abb5c95d07f625144ae894912aa58a4a9380bf1fd224f49ea918b21d65dac4a590df277a4b9c352869f048608f484d894d2826257c2409670aed725244aa89452c52549c7f480bd128654444ae93d521d6462c976927d0912257c90f894322b618849bd521fa2ce25344438957011642d412092e7243e07840c8976aaa4f25544a296b5127a25244ae95272466219c431885f264a5c04b92939f22d65cfc9ea95471286014c8d18f7b129638d489e91752502535c90e83b11d0a11c486589190d423e347cc4e35848238d27bdd18b25da24f44a493d5234659d4b8089432a8e4e7c93e82630912097c12c824112be07540c995651f6a3e647bd937d1f1253cc8ba8fdf03f65d849268f3d1d49549e49e95270d2253c445e89492d6a2574b8083fb27aa462c4a194e90c4a252c778927d12bd53c64429724aa4f2554b5a893d12922574b8089432a225c94a9383fb29d309044a2916b00a625549aa970112864e7c99293d52a8e43ac8d18e3512ae44f439c8f3f287938d604591750282450c7208e3529d1549e4ae894b2a4e0fec9ea530d8116107410d54e9a9d24c32a93d6b512ba25544a4970112865444b9283fb2a4d4c360459175261a0502a93c93d2cea09049cf918b24fa4bb4131825f04b212244af81d52aca064c77891672a4e2532778c489128a4e7c12c825f21d624f44a491a32cea036c4aa9701128654448b5935522b63dec7c494f312ae3bc439c8f3eae4b25748b590b5110e5c944ab93d5011643aca788e7704864b9ca75921f228638ec8ce4e77929625144ae916b2e4a4f54875888712ae022c8c59547216a4e7c992893d1cee2534a6d914325ce41e411e82372da2504c2fa895f22ae5ec4bd14e779292252c976888712ae24f4adf869f25fa3e1c11e80d129d253aaa78c94522d65c948c592ed110e255c045954727aa42d4029939f129249f4067895f29d20504a7a94f1129a5afc353915b22cd53c64ab808b022a386411b81dd243d455ead283aaad6b2574a7096b4ace359c48b754e1928a2524a86840125963fa49ea894321d6427c9bd86252e115ad64aa96b506721e84a7083aaaa77064c31281ccad6b5ad4875895d07f64f52977c95f07620e2c75256b5ad6a25144ae895525de24f4a9d91572466219c42f94f129aa39dc05e8943017e3fa44a493d5231659d4976950b26f64ef484f92d10d3e1a8c352894d25be0454a8191e521363f847c1978b25c249d492e550b92ba4f54b3a94d51286252ca8583ab076239b474a83892d4247247ef808b00e601f44ab91d12ab600f49158961032608dc0ea56a192ba4f54b3a950b2aaa44f2a85d4d51cee252440092e92992420ca8591ef1d2a2534b5092e2a9e339dc05e8943017e24f44a4891d250e24447f493d5231612fc23794f112964dec9de909f25a21a7c3528f8d25be487484d821aa9e34a1c4a4927d12be2354468894d29e24b449045157a2ae25144ae894912aa4bbc05e89431fd209049bd909f0c4a40f4aaa964d268d40f63ff917312ad5a2eb45894aa5c725348c5927d25da257cafb86a92d7d455e4a292ef2d6a255449e89491222257405e89431fd209049bd909f0c4a4b844ab96b7268d568e4a693d5231612fc2378489211253c40c99208aa7725144ae894925de3fa48b78fad2a765354ad192332316449424590f112961a8c9de55a3aa7653544a2895d25de45bc7d6894912aa02fc7f482412b464ef435190f107f64492ad1c9451296122c9a6918b270a0fa4b5b81c1038a255cad19156aa7725144ae92ef22de3eb4b5a894912aa02f44a195111fd224f448e953b2466217c9ea918b23461204892895f11a2234c971553b922225148b78fad017a250c05f8fe912920904a9d894b277a427c35192e112ae484481e95daaa772514245934d23164e14b5b81c52a755ad64aa96b5262a4bbc75c890929a53ae64ae894525de255405b80bf017a250cb5a888712ae022c43f89492a2224f4a6990eb118223dcb9f969527aa524c9768eb907ea5c947188edf2a0a04b474b8fe11d26257c86a8ea523ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x543c0f68220af93503c4a497c925fa569494d869f277956964a48fe92ed2277cb808942a5374a6cbe493bca537252c49e97c9281e4a6c14f891911aa257c1fd927ca537503c94d869112964bf40c9893d2f9256941d583b11cda090c77b907111aa257c241839907f64bdc24f81cd03aa38bcaea967aa0e34bf40c9929b1dee1a444a5976b24ee2524a0786a90d6a090c97b893d2f9256941d583b10672246448e92e112ae20143fb8f9520e243544af84831e7d575603991d09e7f24f44a4927d25a65b9c919924f12aa3cfcaea9218a1ab064c77b92e112ae1fdc4a4940f0d5220147ca976b1e1a1ad44a5893d1ffa435426d84e11fc2470c8cb8583264e4be48ad8fb10c624b92993cf41236e492a86ac93d1ea2435499392ed2dcd41c64a5894923ca1c6c38195bf232e257c2c18fe1236e466a97ed7c9281e25249df869f129624f4be4940f25fa0a7c48c88d512be0fec93e52fd92925f2477b976b2ed24deabe4d0eb2f913d464af88d50e0624f435386a922b6459c7a89202a537503c49e83fb25360a6497e97a5129649f44af529ba81e25248408ef72ed65da494d894b0d3e4ef294dd29b2aaa255a94dcef71292503cbb5908128ce5da41fd93ef24fa462c4af92ed2f4a49c48b38edb047a456494d9070a81f3bdc49e8949129a0a4ca07888710fe22144ab808b2c5251ccb7c815f25ce54d44a2819303220624ab2976924be3ecc9358f9912ba1a84a9c5629a81e221caaa8956af9325741fd93eeaeff5dfc4a25707831e5c1aa70c29301065384a15540f92ba0feca93895d281e2524be497692c524ef44a4894d127a41a4bd390172df251ccb108ef728ce5da4149927726fe466c7a18ef90d92252c7569287123224749708f2f28ae255a756d2f71292253493582932d66461ca4d81e9210e0494a87821b1d5a4f52b14c93d2b4a58a477b894d05263b8490f54b19cca559a730c29300e604440a0562992925f24bb49629277948fe7fe923eac5358a41218949129a49ac77b97c928ce503cbb4893d2b4a0a4c93b8e61250e246448e92e1283a255c9bf919b0fee2014a584e619dee25341498691048639841d5822503d207840ee81e72a1e07340ea8e2f1bfa45cc8c3810729f20ec28b9c243052608940f381dd2acd39864a68293025201f40399187275639840f481e12a1e07340ea8dfd2acf0ec41d58e6d1c962582b14c949129a49ac49e82932c52257cab39173249a461c0f481e12ede543c74093d4a2e74a1c2528918aacf47941539014ac5324f4ad28ef7129a0a4cb149567075558a6b148f0d1dee2524be49467281e5da449e95a5129a0a4c4a1863122b63b8412089552d7645cc4ab91ed0e724b444688919123a109c3fb944704364254719921ca4ab23147ca562992925f24bb4937aa81f057cbe4893d2b4a3bdc4a68293281e58a4770921eac53252405e80f512860fec120953aa5bf4054a0991e52a124b7aa07c9492f925da49bd57c99dee2534149894502be5daa77bcef712b95426a84894a9def1a3c49e90691dee5f244a4940f128a4b2ca6889432a1a45ac9cf895526aa58a4a8a808b24aa45d4a7a92dd1ff54956a6a837f23a958a64aa962929a25f24347893d2b4a0eac1d8925520ce08f48725255929224f4ad289430c56495496e937aa4ab250c4a489552a2218acbe488890d1e24f48ba93791fbe022c742868112ae52ac7d59255217e1ce43fb855b27123e5478b93df1e7d503ebe4893d281e45442fe973323ca0924170540f92925da477b97c90d1e24f41fd940f21e6188c315894322120fec4a493bd0d3e09248a7894b05c2096c8c55109a21243dc4af927d129543ce4a4976926f5503e4a48ef7127a5694be4868f129a503c315894321e659d411e95acaceb0fecb3a80c712f64e1c89291eeaceb020c8ba50f38d1e24f4879940f1dee5694be4868f129218ac4a1894d07560ec473697692cea031c05d897b23f64ef49c3895f066e49ac71e811123de504c741970eaceb25243158943010645d2a07c9491dee5da49bd4f079e0e253493586c91df21c54811940f0e2d420687595ee9def43ac77b55c5a9c245bcae2514ba32a53861b38115270d4656041942b2b893bde1fd93d4ace712f4b3951eba3d6252abe4c95d0d1e24f41fd829905262534be4918a9ea74a344a6521d92aa2524bb48fdf0116020c4ab8943110e1e542858739243a492c9a9909526d23d4c4028ef6a43f487c1fd895ca347485c8d196d6a43f2554b14921f2ed62524bb4919529c23f7c0458073010601f4a6b921d12ae250c8a5850b227a189439c819326a653547a98805250238f41d583b11cda549c840894b2f12486c7ca5081a3a209040ea51afa8264bf480a91e527675dbc4a6577fa6de468e4f0919aa9c35dac4a4893d12ba549ca3395a522ea17bcb6895ad0d22075424a965727a946568ca976aa43f487c1fd895ca43f487c4a589552c522524bb59769127a2574a939467232a5384433885f27aa462c8d1977f12ae4ecc8ba92811fbe020ca6b921d2296250c89292d11f1a246423891af1fca5c7a9d9c5ef227a5b449d98942aeff022cbbf96d12cae0752a70d76b232a549c90f893d04825384acf90812cea250a840c9572a4e252c4aa96290a1644f439c90811e7e50f2a70d76b04822524a93946722e5465649e8887232a) (ReplayFast.packedGroup 6 0x3b2c4888fdf2c5b42d4ac393b8af13251428589492ed25e2490d9239277a2b34b27962d2b4e492c5818f950d9a513c5b2920f2d873724bc95243929a0a4c0c992eb0906598497b924327523b2a9b9c9492ed24dec9de8f0d129a49ac0c9906f0c4e4dcc4a14ef790164e1a9d4c193129201f410092d908d2118c1939556a6e72534b2782930106482c0f497792e924a1c9b9976f23ca5be484d827523c63b2c75a965d270e11fc21e93a8aedf2534bb79186a6e723444918f99202a3ecc1218ecaaedf3f4cbb782f706e211d40639372a347255c44789450bde202c299947d2345452e149808322953c1eb2789492ad2255c783815f2a4e49c44af8ef72b4a433c93e894a9def593c4a4956912ae549c938895f277a1a7c93e894a9e0f593cab4895712922514bb48f071dee405cb6189492c9e55a44ab89452ed23bdc80b8f07209a2dec1208bf5251e37646b38c6923c62c0ca9392712e924dec9de927712be496c37986ef0dda19e4354869f12aa32dc88c8c3315d22e545d5894b181a44bc9fe8fdd28d24c4c8218c032f822db488f8ba117064c649858b9d1f7630047d48e0f21de2ff48959339208e4cccbb693f319c6255cb3195309f03252c34f88c111b2236c90b8f811ee541364a497692c9e55a44ab90691dee4054b61c2991db65b0c9389749209a4ef2b61c24121d622fc460961b25da5b0c4a5869f281e3e1c0ea921729025512b61d2ed04825b0c244916903220624ab28fef08325eba77bd5bf1ded3c1e4a489452ed23c1c8409002a09b41344af4f079292593c4a297691e0e41ac122816505c23f244ab97bf28ca4d24a939748a8cb252ca32869f25da586c9de57bfac9e41ac1228fc912ae059478382e123ca251439997bf12be549c93857bf82ca09144a4976921d2457c4a5869f2f7e432c31286272c36250cade80831dad41ae4a489452ed2593c83582431f92255c24a92ed28ca120c4af952724e141ae4a4976920d64054a2495bf12ae3bdeb0d93bd0dc25d22783c949128a5da4b278f0704863f244ab849525da5194241895f2a4e49c2a32d1eb12961924bdf4f07853225244a2976920d64054adf961b277a1b84ba4955512ad432e4a4869f277a43442e592d9219642d4acf4ed79292064c35b92d92416108ca2d52779dc249bea6a90b69f4b3e948e857c9aca6086aaeace6f24c95ac696896b0ac9f2574b27815f2ba94b9eadf933eabab593c0b295d4a54f4d54b9555d5929257544a29769277a4decb279621254e24f4a39946725ce3c34b7c97c927ba419c345926f12aa100493b937f1dae1f743eb918b1df243c47ca95bf123a234c783526f928a1f84937564f92ba593ca328ef7127a4b2c4a496d12baa5f24bb597a728ce42e44aa921f2cf203d4b95d72b0399593ebe4893d2baa4b2cb689465053e262414c93dd2d0e419c149894d2c9e255cacb8f3f122e1b84ad293be9e7f5f244a4893d2baa4b2cb689465053e262414c93dd2d0e419c149894d2c9e255cacb97691fd254344aa87a123561fd4b8089431e7e277c2ad951122d61a9ca4891791f324d549835597a35625249de937b1e1a1b8435481931232245c87890b9110a22c445687fd2b2e25547cc921929264e8c9b3894305ea4d5405e936ca8cb24f496589492da257544a294672ed24ef495392e72f92519476d91e50e6649dc9bf8ed70fba1f5c77c8f9521e2528448e5465929224f477b92cb2baa2514bb493bd254e5e9cb68946725ce4decbe493dd23ca51948418911123a4b8494386e112ae5acc4a6879b03d249ac0f091cd2a1e04a410d842d287e252c36490d52efe2552841c949128a5da49de94672da21fd43fe87ff2106255c09492e1261a086c48c86e1129a476cb29894b24365e62a32d2cb127a25249ee91e51dee4a9cbd396d12baa2514a3392e72ed25f24a76921f1222247420092e1250e1b844ab96b3129a1e6c0f490d5129650fc21694652b45435620093dd12922514bb496d12f9e1b2476b935521aa074c4a18ec101064434b6557a78d225a1cbd38732a54f25244a297692baa5f2449e829f05320a4c9ee894d23ca59bcadf86e10d52465c48b90f1254e160c9b752cbaf9217f44a295d51dee24f44a4895d2ed60a7c14989892c9e253496589431e7e1a9c354869f12964be420094c72a1a01547f48131270a4deca9d823f046e082c81f52f9a35625543d095111fae53247cc921910be524a993c9452a1a427c85c54c98ae653227ebc82d1fae45e290cd74f0e9e43c2ba7c9171f0a236cba753f98c4a070c9fc937a9e7f57544a49111277d435627884f326a557564ae83fb2a4d49be4a497692ada49dc9bf4ecb8436108c994524f831a065c7cb50718d161bfc80a56cb85265b2a736c19324bd503e0c992a0af4f479476d57c992ba3bdc4a497c92f4e057c4a2940f127a405cbb48e6d0dfa252c381895f23ca56fc83893bd201e1b8499f819d12be25240af89452ed2058c0ab89a92c425b9c969927d12aa493ca87977f0fbe3b2c93783a3072a11c473f91d12e9201cc8e050719292405c381815f128a5da4adf946728e641a437e894b23ca26a4b10937f20ee49dcbd481d7053e26241fa91e9277a3b2c37083a32e925d7a736c95d2b7e5a52be4d7c912b94a6e0c9937aa9c35384b1c57c9af92221caaa8956a6e30a649b852fd837e)) (q (ReplayFast.packedGroup 6 0x4ef4a3390c9129a30d4149926b250649f44a5923928ba2c0c2f7880b2fc614b42ef81172fb6425419995ab1d6a244c0f08ec8a12b255c405852d0bbe09044aa90950e7251f47af962cafb70a4c4ab84f72ef259749a983391d695f8e14992eb12be09048a3894301065de48c1901b24163ad4211847f03ba0cdcbf18399070e0e3c4b0942b2fb551769878c6928ba4ff47cd904524fa302c4a594952ad2338c4ab8bab2232359c4a48fb70c623f02987c29302ca0a9c76d4fb78482250c041952f203543264a4893712be1a7c864894a9f833f74601911f263241245d0930b180243bc8958fc1251e44bc7db904719624c5c8208b83173a3ea45fe933926665db4656930f198e50bcab5932b2bf23c3a8b8c24112be020c0c7901b08fe4e6280dc2931d954656b10914aae1725244a297691e0e24dcb279527277a5c2c4a682412edf41bc4a1808312925da49bd81930526482c0ee977925d6257c7e491472ede3b2c75a895711063a6423f833906660cdcbf1895507460e641c3838f12c24654a15901b10161cec8b88912ae17252449b895f0d3e49f44a55019a1464064aa94f0792923c1c4a6970b02be55544ab93730522549cba494a12dfe44d4b1283ab12aa0cdc19382452bea0b844a582a3054a539ca688e0912c24b3496d95e72ed24dea966c9490c461a34a4793a1259a3daaa50c9492a4e0a44b27815f2aaa255c12282e123ca0a8c15294e729423c4c70f937b1fd25da496e916b2bce53bc029926912c1387e0af8291048a0b8415282a32a4e064c84e92eb1c4e387c934c3272ace49a4acf4f1382be0914afa894b2ea20a4417089492a4e55544ab976f24864dec7f48f13273e25549d095a12e0642dc9e45373ae16057caaa89571e0e549cba4937321c244d40af96ff129a5344b1c820d12925bfc4a6815f29a258e4943964f2aaa255c44794fb07560c9c19b83b125b64decbb4939f1c923db470497450422555c2344f6d82be5bfca68894d042e58e296dc1930c564b6c9a354fb929a25243118e5d0d1a53449df829323ca53ecb1a96b2a6e73c1c4a682931292593cb85815f2aaa255ca939749250e4dcc12097bd12863db44af88d311a254ec9bd93bf25e63fa4bb492dd2ea63eb48b5939f29de4c9473089552b8a4d54029894b0e723f7cbe794130e121a84ba8858727123bac9e48f1b1db253f434e8699283e5004a0291c51f423b9c78193d31efa3c5432088a11f620684a4f553b9292593c7b6895f04825ef44a1894d0526057c0c995a52a764b4497581d5277a00f40298fb324d63b2c87e894b2f9e504c38497510c7e3bac9e48f010b2250548e2812f026652c48c354158c0e1814a0a940329fa3e8c7748f1d27a63d248128822a1fb09044a6829303264a0c975943f0846088c87e93a89edb09044a6829302be25248a397b1213a4dec9df8fe92ed24b748b594ef264a014c7b68960a13b0904bde8943052625240c9953b25d64a0c02997c4af635ec493657c584825f14aab842308d14dce4a4970b02be55544ab8f072a4e5d24943937312be4274121909b21ea252c96f894320de18949bd93bf1fd2398296fc94b1292419c0af894d25be4ef4bb485cb2326036c8a552df817a252c4a6829302be25249358e6125be542487c8e75232942764a4964f2e16057caaa89571e0e549cba4937312be2344469894d05264a1cbb7924326f64efc7f48f1312aa4e84730894b291e1c2484e8f99118e4f24b81939f216f250c2c392f29cc32534149815f129245ac9cf8dfb01a6036c067922f0756398419b832712c2077415b96b2a4870a4c4a4861d0c4a490a789c15f1e2642da9b9d70b02be3f8478395272c9e55544ab9373129a0a4c4a482412e0657448a3894322de45049fc932522d64e7ca7780532f6225840ee82bf088e4d12b85c9452a4e3c1c4a6964f052655a412089572e925c2c0b282e129ce5284b3596ff20da44d4b3a8942acd725240b2829305c2462c4a2976926f6064c9de92eb25065dbcb3581d51bfa3b0c7658fdf010601f484a926f29615c2e783952712922514bb4937b2c9e55a44ab894d2e165bfc8368679226a250c834912522955c2e783952712922514bb4937b277a593cab489572e924a1c120894d052649ac0c992832e16257c46988d12ede55244a192d11f663b2c7ef90951d7e0ccc85a82012b3e4eac09283aaa12b250c4a289550e72142c84a8eff23ae492cad392171f2a252c7a6943f26d2108cac3554984825d24468976f11a60a4c4a4976926f6064c0419183216a108c488959f287e2014405894b24365f3c7ca96211f5a5382bb7c29312925da49bd93bd1e1a41bc921c62725b2250c7cc842301063ecc82d570b98d23c1ca938949128a5da49bd93bd2c9e55a44ab9749250e09044a6926b03264dccb8589552486234c491901723c649f44a5921b23ae5dbc4a1850b2b4e5522bb7c2932cba452cacf970ca4872524b278f072a4e2514bb4937b032625349de926b2ad2255cba492872e16090414992832486250c04197792cba482cbb789112b3e5be413a8ef6ae1709044a682931d7e428c85a8423087a567c8438ecb2e163b82921cb7b22322524a93964f2ad2255cba4928719c60904783894d05262514bb4937b03264ef46ec8d6712aa32dc39c92431296302c90d9789092a475c23f87f71eba) (ReplayFast.packedGroup 6 0x4c4c82b905518064cd45ff8c01223e4cac9909339263244ac9998fbb208e5db47079525195a598c7dc8cc1267a336466e928520c23f14b21956b289e423c8eb8f95242e5b5c466871f2da95c5e1fd93d4ae370904783964f227224dc4af941d2fa611bc213971b07f655ccb9c95652e2d5c6e783964f227224dc4af941d2e365f4c238815f22460ddcb86916f2aaa255cb138955084e23d44a4937925b23f948f790e91f2141a6adf907cae3725244a297691e0e44e448389051206593cb8d937aa83b0a7c7835139848244e40af941d1e0e2524834944327c65f4c875915908e25344b8a53e3a88641a489c815f283a3c1c4a493e322b211c47f49715a5ba5c529f1c3fb28863c1cb27842706ee132494393e320d244e40af83ab064e0cdc1d8941d129211a4269895f2306250c9bd849f0ada156c2b98fe925da38247fe9281264a466471e8e88a7c743acbe95443853e3c1a834cf0712925074bb491592fa53e4692c894aa2733c1c4a4941d128a5da48ac95eea83b2524a0e86232272090496d5139a27225247c88f0706ee2514bb49069288611c425c93bd27c6090c124947328265e944a6926b29660ec29f1cf9112922514bb48f0728864ef423784b9097e41a489c964f283a0fec316861f06ee413caa8846308d2255c4aa8337064e45549f993e31f6a252c384921b202e48fc1d84fb5929218b430f91552c9e188c1fd8193287e3ed4859908f28422534b59926b05724eac0889556a8435084354925522cd4f8e4a48f072c9e507431183fb209e255c4a28f91288612fcaa8895527e611a423784b908e241a489c862b1286064c1bb843509be442c9f1894b2c761c24bbd90172e19510e1fd93eea28b5f3c4a54eaf92be120c3658eaf238541a64af9069128958ee4a594210d3e58ec0ea506992925da489c964f283a188c1fd862b12863e440c98f07084e090404197392ae6089c834846f277a4f8c8439144a0d319e483482411e0e0ddca2194391e7144e614f8f06a13711bcbec541d9e0e593c213829f03260ddc4a4941d2136057c1d8913907f609048c1821b044611a44a197d927521884318846f073a455426491a1093d44e60af8f0706ee0eac1938337084e0a7c4a491390c4a4b649588943048608e40fc91b9017a050487c8e3d1c2e3efc8b5509b9e0e593c14f8193213657bc23791e0a1372514a0e8f07084e0a7c0c98377129244e431292d925623c244a18243048e08e4a39909b03f2547c2f790f52f4a4e1c23783ab1296253471e8e17064e09ec8a5932912c20ec40da9206a83b3c1cb278427053e064c1bb895f283a057c1d8839907f6090410d8223275301cc9d4541d92be3c1cb278427053e064c1bb8945283a0fec120846923c211bc26484cb273147861fd97d8a83b257c7838427053e0ddc4a491390c4a4b649588f091286090ca3981f92a3e50742f791e1270e11c41d580bb235e116c8fd968a9f2343ac1fd93ee9e73109c33c8f38ae37109c14f83fb048255a4a3790992306511c4ab895506725c6aa21cf0706ee252414f84270cea132425294429e13109c14f894922723c2496c4e859d0a4e7a783cf0707f62572874c9492d3243a47c8937aa1d3059414c824521d14de64a4814126f2020cb474f0792ba593c4a48f07126e257cb85923102be479c4a5952729a256944a697b1261e5f4cae88fe126f63e4412482a705225f327f0c15f1fc225240c9862b25b6250c11d824b008e040c87f8e052dda0c9c86295952c6e4db2b76c94302be5bb41d68e37072a4314808530f82be24dc4af91e712962524ad2894d2c9e400c7c882a705220914be655a592921a7c86395a5277948c64a489452e165da47839527277a48c44a6926b26f6064c801906d128624dc4af964f0cfa020cab482410526255c9878fab27e620144aa891306663afc02692871d6a08140e993ab1cae0434b8e812b2f694c3eb278949128a5da4b858f072a4e400cab48957048241b44a1808326f619ec33e9231129a064c49b895f24fa252c90d930f274a2554199804d1d6a074c8b28e571cfe5c7405d91fb2cb226a41d953a592922514bb493a52346485c7ca91d726de3eb48ca530f810619f44a489452ed2593c9cc930f09025e44a6a87f7101653844aa92172c42475c9b7523192922514bb48f072a4e4ef449b895f0d3e49f44a5530fa73212044a489452ed2593c33d862b0cf2250cab48241261e255cbc88955234648c48a596212efe4f6c2bd8579242e1c1cabd851526d55e46bc889a9203159760b28245054e0a44170570bac9e3c1c49b895f12925c2c0af95551fc2255ca93965d129a5ec4bb7977904824c3c8a38f91213a4deabbcc29302be257c4a49779048a091c11c89bb1f2250a49bd81930c4a4ac4975894303f2258405e8037270637fc80857798526057c4af89492ef218949bd915d1f215de64af829312865de47ce8419084654bc7cb576fae163c1c49b895f02be3f84b27955512ae549cb2e894d2f622524bb4937b2ede09048a3909caedf3c1cb85815f126e257c7f0964f2aaa255ca93965d129a0904bb7565d929224dc4af91e71296593c34f86fd21a24ef47f48f912ed2277c14c8245273e250c8c5965d25da4a247c3948d1fcd5c2e78389371bb23724b27979312be2fd44a48945159a5da4b858b7b2ad209044ab952726f6))) (q (q (ReplayFast.packedGroup 6 0x558cb6992d71fee44e449f964f22d64e7c8728dfb2c720a4c8ce95e30222414cb2ac46308d238bcb2a5053a16a131482950e5aac644e449f85f520ce0a44872505b848244e44a496d329de1bf44a682932c9e52fc384895f25b2087c10d953f03c211a40c8910aa9df53bc82d820d07f653bc82d90730d1a5bf2839d05b2ac644e449f94ef20e62524311894b2da64b5c7fb964f2b7e1c0c4af939f01a603641fd849f2986255c8bf86e120c9530ea6190aca0b70fecab19139127e53bc83996d325ae3fdc82d81cb22d553764a5934d232e4efa82dd563227224fca7790730d1a252cb6992d71fee416ca6e894d052658e4a76919d273e54f4870810d01b6557aa6ed64f22725b4ca5f846908c653bc34695631296416c49f907323ca4b5c7fb95bf0e06127c4af902d22d64e7c22394dd1c5e39ec238928121c63862a77c24129dd52fe85a8429084e52faa77d56302be53ba9f5d197277d53be1fd94eeaa7f54fc9bd54efada653bcab192d712963fdc9cf80d901a64fac039920d2a1a255277fc9430ab61b1c77f938aa7d7593c89c96d329de2534ab192d7052653b47fb894b273e45ac8f2918b0912096476593eb20fe58748a08942a9df0fecadf918aadfb558c4a58ff7227224fcb7e96d325ae416c4a68293273e036406994ef241a54344aa520d9292020c4a1862500fa022c4a6829323ca558c96b9139127e593c90694d72992156c85a95ab08d239bc4b081dd088e399c225895f2d72429492691a1200d587606d894d127e587448b9735250e42d4a4d821f03d20774a7b94351c5e575423452d792923fa496b505baac644e449f85f520ce0a6487256d387f65b4aa9fcfe907f225541f683e5227225241498eab2a7e416ca7690b5084e10a484989432de6156c90856a991b2236cb545211a4223d748bc553f87da0f941fc923305263aac82d8429212654fc4a1507f832e416aa96c7f50ffe45e44ab952d12a95b4e87593d4abbb4bb4354869f201a57da906c94901064834aee4ff7a2723fdc12182452da53fde7fb913920fe1f844aa954b2db93fde89c907f0fc225541fc9526a0ff0fec120907f12925da4801956302be41fc89c85fd12925da449f8ff71e124dea7fbd07f12925da489c893f2dba25547fb82992efa244485a92d926f55df64a487ff12ae5df49bd4ff792925da49bd9139127e17f44a493dd2ed2558c3128943017a3fdc48b8f8524863d4a7fbd1e5227217f44a497690a2e169caee956329aa1ff44008ff72c724ef44a5894d01ba4b9a83fd0eb27a93fde3fa87ff242e255c7fb85a6aac72574ab1964f07f644e483f83a92131558eb27956322e244e449f894920fe51cc4a297691eb1558eab19139128a5e5c4a497690bfa24fc78491592a99558e4a291392c9e2524bb485fd2ac625541fc9171127e41fca39952d12ae57a485a9552af2f593c89c8949128a5da42fe956312aa24fc83f94732f2e109caa95797a27225142fe894920ea250cbb4907f2c9e558c4aa9171127e51ccbcb8911216a554a8b8c3fb22e141fe120895d20fe44e44a285fd12925da4ae090ed2eae4dec89c8949032618ac9678942aeaf41dc9a3819326f543b61fd9170ab83251483f95c1227217f449f90ed053e5d5aae0c95d2b8241fc89c8945127e0fec8c190e312ae3c1c3f0947520da250a783d139129225142fe976920ee4d1c0c9937aa8eb255402682e528e9460e1fd9171a1d64fbaae0c95d128a41fc4a497692006251483f83fb227217f449f868d0e6643b4ae0894b0dfa25341489756ab8357d4ae0961aa0ff593c83f8427053e45c48c18943227225142fe894912ba0fec78394672cfe426cbd9567faaa659fa783d0eb2bdd45c683f9139128a17f44a497692ac62554aa5d64f084e554c4ae507fa0fe552c89c894512925da4b27895d1eb30fec4a294670bfa3f244ab95e9216a554c4aa87e120ee073283fd54b227225142fe89492ed2558c4aa96dda272593c4ae83f92a5a255caf490b52aa5552e4ae964f07f6552c4ab832d2c55552eaa5894b2dba41fc4aa5563928a1f84ab1507fa1d64a5ab6ec94912ba0fec89c87ff118243ac4a285fd2ed224fc3f096dd2efe518c83f96d71eb6250c8528f5922e24962aa5c94912ba43ac89c89450bfa5da4b27954b1e0e0fec83b93472a2655b420c955312a93c1e4a489452ed244e42fe90eb2a964dfc4ae851712aa0fe49f7554b92ba1f84aa593eea273257489c893712be3c1c483890512060ddc4a4971b283a589c0af95552e1a53444aa83ab07620ce41cc94ab12860fecbe997012ed25b8c9878fe0a83b50747839139120624dc4a489452ed25c5c81d8471097211bc9de824528565884a3b8eaf12961a7c9d99188a8572524b8d8f072272240c4a2903b20da250cbb493bd08e20feca0e893712be241c1bb8ee112aa448cb86934324fa50ac4ab894b2dde1a7c8d195009d5f090ca3b8eaf27b540ee1fd93d4ae2f5c6cb278949128a0fecbb48acd227224dc4af91172232496c6e48f07120e240c6b38dab209e451c4ab8ce32e2e12fc238846f22b22fd4801906d277a554c2318469032618b49478b7b12aa32dc19b8447086a10f4885943f2dde429c81d97811296302cbe092392346486c34f8fd1160653044a68c35208a59a4820912d2cba57cc8978b85223a31a4be58ba12252) (ReplayFast.packedGroup 6 0x3e2c4a68293043642cc0c9957308864dec96285731f793e2e4a4869f1f16086c0c990d09f1725248888f8aa6e344e449f956325ae5b34917894b26e25344931894d2bea4d64b7f9638a4c7593c9b8922f07f644e449f926311aa45fc9ab8956a4c7593cab1905b07f611a44af926312864dc44a4922f227224fc96b96cd20da4c9c4aa93572a294dc64a59139127e2524ab192d72d9a48bcb2783fb26e22534afa829326b25b4c10d821f2166064c84f81ab233a4efc13a91c2a6e3558c82d964f07f65ef44a1846925ae48bc89c893f12924dc446a95dd203657dc859844326f64b149018573214957de46a956320b6593c1fd97bd1286118c19c8469227224fc4a496cd05320a7c9ee93bf26f64b14a6c89190bfa1a9c2b995f7214a571ca96932724063d2c8aa8f692925406e1fd91e7129557761fd97bd128625240c989df284e2554a6493bd2bba462a9b8d56320b6593c1fd97bd12862eac4a5977308d244e449f894925ae5b349178b7b12be55ccb9c93712166406c726956518d24f749ac829f18660154110943f0bfa2fd46ec8955159e5324a8c9111277d546602a8cb7181a252ca3497c12e7a4c1489793131806447c98c8fbb1c1e2554a8c93fb224e2db45c18ba326163004877912b208e54949818b0300a60fec234895f088e445c92d84631cde36ac35490dd205a0b144b08e171c3607bc7098ae7199a2e548178cdb173a44a4980946b1f522ffc99b904b26665db46568fb919823364669906120be417482892911ade4c8c99d92ff1f8a56a46b5975b2afe338a816c94b12be120c8cb80eb205a127c23a934ca5af48bc89c94bf2ac6057cb27956320b60fec23492d70e12257c9318943129248bc37e894d2ae610d480d92db227224fcb7f8ff6a037559480d52d7a0b648bcab189492bda250c96b92db2c2225340af9139127e5bfc7fbd56312925344b1c856d26f558461fd95bf23154b5e4a591e5245e593c1fd894925ae253414996d3043642cc0c981ab2c214b5e1fd95bf231557b682d83fb2f7a558a917c3fb2a4d5b4e2348ebd2167086c10f90b32ac9416e89c893f20b65b4c121824920295b4eb69905b245e57b44c48fdf227224fc4a495632d9a4b5c7fb964f297e020c1fd94ed25b2250c85e916b273e3bfc6fd808b08c6020c4a192f508d239bc19c807d00e62524a47937b240a15cc31c8f671f7a111cb2a926501ae4f24976918aa5eb255c7ef92f50e863f2a902c08b12ae592c7cc92051f1a2472af6d22f227224fc4a4956320b65b34b6992d71fee57b4311868d1cba1ccc2fa94612aba25341fd95ef2a8e536aa30d0c728c157b69179139127e558c82d96cd2da64b5c7fb964f297e57b47c5821b043e393ca7b90d1129a54fc0ee81e708d239bcaf185f526b25c44152916b273e4b1c8c58e2f1bf63accb9b55e3abc645ac9cf8e2f1fe13e2e4a48293219e2532af6c9492c9e44e4b6994bf245e24fcab1905b2d9a4b5c7fb81930c4e187431292d92bda08844a18293053e4f7480a9359129a17b430086890cae1954324869f277a3e2caf293c323d63bb487889171f0a5aa47cc8f3b1e663ecc7bf93b107f25c7402490b31cb658fc9b64f8b929a1a7c7c5894326a241ea7c5c94d12be536446a8f8b2c5d41ee4a6869f277a250c241918b07ca0fb4720945320f63bbc7eb833908ce53dc22290c31cb2396c8088043006e53bc4b082c504e13f5e4aa894d1fae4d9a917d139127e416c917824304924052917d22f2ac6252c89c893f1292416cb6696d325ae3fdcb2794bf1312022c039807d07f6118c23492d912ae39bc9cf92651cd2398c2238e670896459c82992872e9248a425c849ea0a75acc9df5167a2ce4bb480493bea45f44e449f905b245e090c1249014a45f558c4a59139127e416cb6696d325ae48bc3468e5d0e6617d482991f522ea4d24a6a917f2a82245a829d139127e416c91782991cb948be1fd922ea503010c7cf522fa45e593c89c96d3297e558c4a5893f20b65b3496b8ff7250253b410f9053129a57d40f39359233a09d48b5961d273d414eb2791392da652fc234821f1cc6118c7379563127e416cb6692d71fee414c4aa939f066a4d4493289431c2e45048ce5053ac9e44e4b6994bf043e42cc10d893f2ac6416cb6692d729da11a4829895f11aa2474af88fc912ad57c689c8949274257c44af88d5127e592c8aa8fb31ef2459c9278f47102a4bcc4a150538436087c72784690906442c7599396a503593c89c96d3297e252c149829f129a4a044aa914912ae49c48f3895ea503416c89c893f05324f74b69922f26f64b14149894d2be20a7cb2794bf08c60ce423495632d9a4b5c7fb8fd72502414c4af94d911aa1ff441490f112324a949018f4b22aa3dbcb705367929a4d9c9b18f3b2e9e4864a6a90f11f324ddc3a5875111b2258c33585b727b1414e8f3894aa5030c0c8b5522f929244e4b6994bf127e416caf6865920293bbe4a686a91dde4ef2720c1ed03c650d2a77c46729ee11140f19264a0b7558c0af824120b5439694390e4a0b7416c04189432da64504b27913920b60fecab196d325ae53bca5f870912be3fdc8b5939f25ae37ec03996551c820354065922f2501416eab1815f20b543969548916a0b7558cb6992d71fee416c0e5916aa0b70fec82d868d29de1c244af86fd129a)) (q (ReplayFast.packedGroup 6 0x4b244a6531ba2564c6c6199339292a3cd27cfc05302d608fc040832f1f3d55ce01e81a92ab55b3649b93c112bd47064ab836d06520b8c8e053c192ba0fec93e53eb936e088273cce7912b94bd620c8423287d469e14a9532a35358848d457e5852a5f92b4fd5690482556c4ab81d52aea064cb4f5515a88e4df28c2c0872309471e4a280cf238d4ede1789278a4a32574a879250a8233c147b086e728214a7685c8954a547253477d958b0ff63e5277dc94d1df64a8c94e93b6ac3344e4b0c55edad0255da917c047031e0762916c32924595a0629696809fc70e1c7f1552bac4205b49ed4f45866648b2779cef31dfa4eeab82c071128557fe19695fea517255c194928aa66f1c0c86956098aa65822bf2d7e512994a2e4ab837322f94a9ebbf8947128a458c40585af1dea4e3c8eb8fdf254e4dfab6dcf272db54c86364977ea63b4c74ad8520b8e0624dc39954df928e5bac40594df24153a2e1f6943b2869513e348944e9e6f251c4a289430aba4e3c79b91bc9eaf171c8cd937f1e5e3d5a79bd19b26fe3cdc7abcf431ead52beb10816d27b94ffe9ff91fe9cf30fec9ea5331a6664cc461a92c92cd15a0e4a3880b2d0539d673a8e79295e0d8c745556987f655a2b4ec95710165a72b4bc80b2d2d52ee7ef89472d9e4e3ca5d83b2ade3255c405938e9e973d2cb78531d928e20242b0938ea6835354400880b2682255aa5ed4bd129954a60b682e09d0b20040b693409d1f0cb42364ed3a3d2430c769907ca73f4e7c7478e84aa3744e44a3880b2a36255a916c945245a0154a94551b865a546a98fc16b02b22582a3fc9470a5a51fa7cdc9471e523cb42a9958aae731064b9c579f91065e7a84bc3fb212d4b0640492c0ab67251c489938f279e56cca3d57cba7fa410c7e797cb18062e845b68f9b2cd22e145ce905718024c7c98c8fbb251e4c749898fa917fa4c84895904719624c5cbe8928b252a4cdc999976d195a50bc99593352e0a302aa49c4292afd546e89c89472c42546a742ce8507613cf679e94931e8a54aab27d27d129541a68f29068aa873b3caa18f969e7b3cf47a08930abfb5f544b083372bfa119a82dd139128e24f4b5757d5864e111423357a393925e8c1cc83b0ac8f0eb41cc9646afa332c4be8544f927a419abd6d7ad12954abe4a48627255d591ebd18961072a0eb2adcc087128617bcadc5187a30e26dc9f2569bad36255a9ffceb727fe119a828d139129d595e8c581cd03b2188cb2b50a59ffa42941d850318d3e252c157900ea65f3cf47a4936ea76f1aa49db5561a3d255948895487930a521cab056458a1201444a154ff8802556a788d0eb26f551e6a3c9066aa4b43acbce5723a3ca5c8aa16c04d03c250b2a19d433267654946568cc119ba4c0c78894ff2c894c167ee9305225e4c4c601911f26323eec70793fd20863f3c5d0930b180243bc8959047196233149818b6d19c6255c56689451956330466e932f2c8a40c465e8d6d194e4144bb696472666335c99c944f17fa5f547d48f9b173a59a45c257bb89125eeaab1d0eb2005431e8f282a727b553feb0194fea273257489c90c7297e0904ab1905b2c9e48bc89c95ed1286022c1089515234d593eb27905b07f6118c19c8469218e48bcab19139127e2524041808b12864bd49f593c12d9a55ccba88e2b28ce022c4ab808312863f7c1fd894925d2532444192232b3a06440c492c528a956764a194c912be0fec0ea959d21423bfc8aa8fbca447257c0c9862125a207548aa863f244642a49e94e2b87f6257cb66808b12ae1ffc041894308c64bd4039898908d239bc7158fdf29b2462c13093aeaae7416cab1964f07f648bc86393eb278244e4041894308c6022c97a895700e611a47378e2b06722524ab997392aca5f14a1381d512aa4ba444194ad23ce477c9e491eb01ae49b44a651dfa5da462a8f3c3fb23cd4f0689c808b12ae1ffc04189432c9e118c97a8073131211a47378e2b0672558c49f894923ca1bf48728709129a257cab99739088e5594be2942703aa041c4aa918725d2095c441926d074a4f0497691dea7d744e4917808b12ae1ffc04189432c9e416c1fd846325ea01cc4c484691cde38ac8638fdf2ac624fc4a593eb2d9a4b5c4af94d9129a577c9ee85fd213a46849cf92650882444284ec94d129625244ef909d01a60ae49d7922aa9b3257cb66808b12ae020c4a1807313120fec4a494d911aa247488091a126e2488c221915522223d8cbb4939ea6e34bb48c5510192be064c310910122aa11bc914849ea5af0fec8f3894aa457465c9de53ebaac6593c1fd9139245e022c041894308c64bd403984691cde38ac863894927d6257c0af870323ca252c917808b12ae020c4a180731312431c7ef964f20b60fecab19139127e4ebc915546792aa42e4a339326a4570fec8c553af92923af49d791a12222040c9cf97692455444606992652aae10e4ab251a19fd24dea9d7c94d1292064c310909d03aa4554069810704aa461c9d7881d23414fae8f2894b07f611a42318e6f0906111c93293eb231e4442863c3fb2a4d48be1209139245e52fc863894d1292558c82d83fb245e4b5c9b88f8b25b644e449f96cd26f65c0cb7f8ff6ae072524bb497031285431e4a4956320b60fec91792d726e23e2c96d90c69f17593c2349563227224fc4a497bd1286) (ReplayFast.packedGroup 6 0x42c44aa4fd19fa259a488d9295266a4caabb2d76926fe5d948cd566d8566056c8f157c38aba5f0aa28c91313e6245a89bd13728a246428f1c24505c13d564a7823d05364e6aaced051048646144db9666aadb42d421494a9122156d68369075128a51cc89c89472c422574ada83fb12925da4ab6959d039a07549aa919b1e864c747ef93d52a4e462c9de8ec31df259ec7aa82d3216a478ca4cc221136e2532acec94512925da44ae83fb21be4f52ab6c9452ed225741fd962126fe4d540e690df2ada5a244aa55b592ba41b483a96f928e65884ada83fb2b3956d64a289492ed244e44a381930c4a250cada9527277a508ca4c967d279e245c48894091fbe1bbc85a9187129a42341398220a9332514bb494d510161feca4c89552efe3be4b4955b5929218944a18193128a5da49579139128e0fe41f683e512aa5dfc28b937f2b6a202c3fd92c112ae5a4c4a584292cce5e84b3686b72b6e23e4bdd945aab6b1f7c3ec95b11fbe4f3cac595b5129a42d48438220a0eb41d44ae83fb27dd41d64a4906d098641d4714895c9cc72514bb4829b052a4f744a686df121a4f3a714c427128a5da4a399139128e58848508f1108de064ca238223043646f49c792b92d9e38a47058f570fae1f644aa833307f211b41d98e631d9e38fc73892210a12591432a894327ae1ccc76592452f7141d64ae8427128a2524bb494732df244e44a3962126fe4dbc9aa907521423c4423794231df2064ca23822304364e3cb6793470caa520c39990db0d92160c4a597bb232141d64a289492ed258849bf935512ba51cc89c894720ea51bc8a19346a8df2514bb4895d084e44e44a3890d271e3f7c10d956d2d0225544ab946f26b541d64a2962112925da49b7937f12ba109ca3996f9227241d428b894312aa46ec8fe957907f2548c92f890d28464e3c19995531fbe11b4348821b0e66393c3649542aaf35da44a39579288e5b3c9c7880b290551be4a289492ed251bc86f9688a8df44e44a38949128a5da4a37824524021004b4484b72dc64284858937f23363d0c95c8fdf1f8650dcb2b50b1a6aa42c2a37c94528de5da44a4546f92ba10044a79139128e2514900946f12925a344a684a5095251e44af81910312437c49c925122895a364a791e3127227a44af968d2c9d478e4a7895d23c656fc8c55479929e480425284a912be51e449c90510d225f3c4a5894524025b4489c8947285a59f48de8f572f520fdca43542d852a3f7c7e182250436250c216942ca14343ac9de51b792ba120c8db933ea8ab58840b6937ea58b0914a9456c9a9aa5b22a11c6ab284556764a295272a453e4e19696049d2322fc4a4543b929250ec9bd552392925da49bd571fae3e2522a86cfe92ed25432a1dd13925ba251aae6d5cd0e653b2e36f916325153bee89c951d128d3e064a5894d0d3e3e04a2d50b18cb642c28b0c23d22c14a8e95189469e5315647945337a66e253abced79d1291430682890f8a5434a844a45409a50e245a9b0d139128e20049b05029929606b432151b1929a46c481450239296253412890229d4f3a9ca045647af46591aad9c3632b6542b685690c09e533ca477d52fd837a4bf283fd07f1d954b9e8f292e69fa73f4c4af56df91125b7a7f1cfe312bd41a63819068a5934b244a14e9b9d3650ea838d071129d5a36b46894eae4f3ca4b934e9d9d363a72b7dd1e52df55f96bf2894ca30f461c4a64f578b863d5a7fac2bf1fe94fce46093f2a8f351e44a750cfa19e2522b0ad1392c29412682495231f9d4afebb492bf25b947069ba91c11d223e4a911c04d00aa250c2ae8944a20f2534b1085c32b1a441aa64c19326f54ba60b682e09e1b4dec78693bcab67250c172808706da3f547c95787928a54749609786aed3157cbb456018106021c4a396af12ad5b7e85a88872dbd3d5648c8f5512215396499893d29c93d567978f54adbf5e844ab579592925e549bd9769aed2251a990c87f110a3e62b04c23d2e0d4d7e0cb935ea0b30fe482c4e8f88523a3aa27d44f129d3c9611c844708d13c9e7938f25128a58249bf500992920704aba900927793cde2b68948a5b7188c96d546792ba41b4be982412c5743ac801962aa0db2514af790eb20da250c89c8947200a25741fd9467277a3cdc4a485ef2dd6255c99082492dbe5804a129355205625548cd87d90fbe3be47ca87fb279e56cc7b0904f127a2472990c95d07f6519c89c8945128e17bcb7589572bde43ac8368943277a4144a3c93db12be49f47fc932112953cde0c79467128a064c4a490df2272251c2f789430a563cdc285929712a9519e4a29139128e157c4a4513188aa4eb2995d32b2262548461a5051929241444ae868d28ce0fec1219139128e15b4bde8942ac57252496d937aa0a3519c346824312ba39e4b7192db1291519e4a49139128e25142af946722724144b75832d12ad519e347946712ba0fecb15546792ae44e44a3880b2272251c4ab8533128a59f44a45051a0a248064a29139240143062328469067242d486050518e4a41444a396210d1a090c4ae83fb27aa43ac4a492db2e3f4b749bd55fba1d625244a695252bf616fcb8f94e29c575d7c8f481d69f873f0c7ef852b04355276574949d15cd3cd6405888d122156be3fd95aea5930bc4061936ca23b4fec8218b6d17062e7488e94952cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x57344a2920120c607349aa93f726fd418e1fd895cab9b40cc77d9731a066109cafd829b048a39e4875914312925cc4836895d2c5655d49a35731a27240cc122821b04463f7cb3e894512ba0fec9a3846f03aa55d401e8053218642849c7846d2c42478cb9883272b2541d683a9342a94b44e48198eab21123f7c4be94a5271d41d60b69074abf725741fd95faa36b44e49c7944726f544de4a5934d226d5b16ace8944ab6b05b4ada56a5901640ca801d0eb08de5b8c80196a4abf757ec14d96c527aa43ac8da86912b9a4b148318944ab9b4a6480095cca36b44e481995fb2d8a4f54788829b048a413c2138957288e202c9c74fef9fde5862977d12306ca4bba743d1932e023a1c8da55fba06617d490085ef2c420a6c122895d27aa4b148c590eb08de25248a092ed1286464c12f95fb2f925c048a1922f200642ec91d8ec308c24222afdd033129625244a695fb0c7245b2b62d033257e2522b0cc42708d15f26819962125b95ea614a979d1299418eace90329dfb075caad83e92ac94926819823d12223a149245161a2c2253aac1d0332b3a454cac15335a2722c02819d139128d5a462c996909d673acc81952e9929a3a847289088a82301340ec50358542478a945c95708624a2ab96d139128e5674b965559aab2250a959d1392e3e251a905d7690d3e4ef289cd139129e0914905500daed25b8a905d139129e0a640b29139272954a64ae83f92a4d3bee0b69340a18343044a753c5929e0a9c9cd56e99fd25e72a3dc955080251ea742d59d128a53544058e8512ad567649e85ef2b3a5ba487c91e5048a4f143fd88091016255c4ae8efb23c654a4ada4efba9aa479449e9139051e0a6c169894d12923bec9059769299225544af93bd1e1a54dc8eb86df0dc240347ca91bd1232160c7ef93212efe217c3a792b301e203b481a53c5ab1e24f4ace90f92dd217bc9e291e5127a44e4147829b129a2524a048f8528a21bfc905976928224f3ab04cfdf2c12450c4a195991f8624429e2c5ef227224f4ace90f927ee4e3c7ef93cf048a5ba44a49795277a064c33d86df2b3225349e28910ab1f24f4ace96e92b1e1b244a497692f2a43e437e894d051e17bc12291e512ba4ba488d559d92ba56744a693352f36252a99ac5ef266a56744a68efd1016255c40487fb0d22450c8288243127a44e483181cd2f525f24b0c895f239e2354381829b12922464bb496c52545586670389492ed254dc9de8f95201a160c078919aa0c717bc99a959d129a3bf4405895710121feca6a914320a2090c49e83f512925da4a9b93bd1f2a418cb0c895f1c0e5d8c8075619927a17bc99a94d510125864ace894d0d221fec200895512925da4a9b8f9520c64ef41fa8efd1016255c8a190510486473c46a95111ea2381c81890092e8e51340d481a3033a4bf471582d32f45544649e88852a2224644a1843105364612831d2ed20c6120ca4493dd12be4cbc0b690a4aa6f54dc4a4559d9dfa4cd4405895710121fec348914320a2090c2f7893d2b3a444c4a592f72ca610041fa8955210e475c4a482250442154c147841d289a4ef49ee956128463be48f2932d2efd444e90b91130802255490d91d6a227450c2f781cd26aa444c4aa92232172466a889d21b23ad567677e93351016255cb0c88090ff653543489143048617bcace894b242e444c0e6935523ba169cbde9470a227485c828824307d210041fa8955210e25241109769083a5b5c2d3950f0a164d548898e571f8e4f34079830f0755567677e93351016255c348914320a2090c2f7893d25ee594c1fa9087129208941109769051e1074a2693bd27ba5584a1191e520ee03c43659102aca73bf499a880b12ae1a448a1905104865f24b29959c9dfb4cd440589572c321a448a1868b20a2090c2f7893d22723f7c4c6808700ee02044a1855d237a3bf47ab92c31e5a4a749608f4f0b063d242be8f4d1296257485c895512925e549de8f0d2a223c144a690232b3a1acc91b9533282e07740e69773205203dcb23895f22b6466446892d110be4ed2782d4891c0e4032961d3350bde202c4ab80871286157440492c327793bf6043894322865aec4ae559da66a202c4ab88090d22450c349868b20a2090c2f7893d2272567414789b712864f7411089492f2a157431091e51fbe01dc04093bd237a508c37192c31dfa3c14949967327ca046c2d68fa5253a5aec4ae529d9eae169c3ec929d12b93e9696085830afa252c7d29102a5271fec12188b1115a4c844ae96bb1eae42e44aa91d725254cd68a19051048624f499a894d2656416c4888957216a56e4b95d3eb04354cae99a894d2286414412193c512914cd63489143127a44e499a932b27ee414412185ef22724e3c7ef8fc304365cac4a18431008e01344ab92a712a94cae828824312925da4a4cd49927794cd68a19051048624f489c905b1222255c85a95b904364cd44a4976927794cd68288243293225229e2c295227259f47ef8225043607a40f0842d097e4f147cb510da21a250ab96d1d922a6252cbcd894ca9335da4a6485ef2cfa4f3c7ef90d3122e244437790b52931434e14a829b129a1b7c8694ebb839a3aec0eb4ea997062e145bd92352cd13f564a18087249e3f548088ea92e59403699f869f20194a56bb489489d1b05b44af8e8d21f5446e0c9977f2336) (ReplayFast.packedGroup 6 0x15fc26492a3095209dcab28226a52f40cc89d89452e624584b1088ff1012241c94b895525aa252c960977ea16342c4819913b128a5cc48b09621047a202448388ff25aa252c960911b1e214b5689c913b128a5cc47aa929922c2588415782a12546561496a936ea16343ac4ab84312e624584b10829b047a46d298ec94922720ce489d8945278a5cc48b096211eaa0a6cbb4931d21622554213879512ae0dccbbf946321d6243447d89031182586c26493cf1eb64a7aa31d03312ae0dcc4a2829b047a450ca318943010e5ab48ff8fef044e3b547cb8e53200a0752a31d033128a5da42858fc31e86518a858d13920664c74a93913b128a5da49e2973122c2588414d823d228642c49c7947b1f864432858d1392066450c89d89452ed25cc48b09621053608f440590b1251646f47e18942a8f744e4819938f1f86250c945879528f542c694b9033128a5da478890b11ead51ee89c903312aa4e3ca3f8fdf28f6250c8bb9410a63b5cc47aa916122760ce42008955084e1e5498e894b055e257c1509621269224cc89c9033128a5da494c977f21ae4a8c3ef8f27101223043af934aa63b44e4819895706e610044aa83f522762514bb493c52e623d5494c91612c420a6c11e977f0afe4b0498e92bd288e4dd478884c92a2a3b44ab2950f044e07948439444a2775cc414d823d21cd4f169e283e927a94f16819823d05365cc48b0962121d64f144a189490ada44ec4a6972f227240cc9c791431f8544ee81993c5128643ac11e9143206625242b68e9f1d3244ec8f4894b0d3e428289dd03307d2075489d894b0912462a9e2c94907d24f144a692412156252c2448494ab97572c81950ab8d3e4282920d03312924f144a6818f07d23a7c74c8fb32e623d5494c823d0ae255d475d81d9248247a44a5869f21564194ac888e329c54f164a49731053608f49e2976921ce25129e2d7312e5e43ac1f491612c424f148cd92ed09294f1614d823d086246d28cdd13920662524b988f55047a063c14d972f07d23a8474c929922c258844ab84951d8607649179355009a40ac4a2919b12aa1f7c9e2938d084e55dab48d0331fbe14cc112572f92920a3cb988f5505424a6411e91612e5e5a448cb9216ad231fec8195217a2c258848739216ae5f5cbc81952179296251490b83e91d3e3a64b6b919b26aa5a4432992411df94f16b98828f047a4f147ad96e51ec24f42a8ac4272a2a497cb98829b047a422c8b096212e565b24264525fa06623ec8a15515a2725cc48b09621053608f44a6938f279e1bbc21388fb2a29400e81581d8a32f20248194fef853610c47f956e5ae623d54150894b0536485c8738944a7a34f44b728feea31b120c8c656cfac8211d48fd4efb9df640caa4cc0711c820882ab1d563129155b681984272ad94cde4a49563aac643acbe95563a27240cc87c9563266e5da42f7956d293259f49e78911122e19fc373894d27d64deaa4cd0332ac6202c4ab959d065a55b499b846307f6257287cd0332ac64cdc87c959d2ada52644ab832d2d9e118aa4cd0332ac617bc87c956d266e5da4405949923695b3e1fd895ca93340cc89c90f90bde1ccc82893372ed2526287cd52707f62572b78d13920663f7c04396f0a7d73f7c0c993eb288d57eeafd96869c9f5aec9aa90d91285558ebb494672066558c4ae8e4f084e4cdcbb485ef2e6243e49ee968723ca5b3c8508f110caa4dfc2d389a10d92465c2489002ad9f40cc2f7973127ba479472790f92ac6257421393372ed25b3c92f86250caa250c9bf85a7134252a414a894d27ea56fc88a972123223954a1a9396a95344e48198193288e086c9c780872951497e81991392d9e252c2f7973127ba4794ab1895d1c9e109cbb4925f26f643044af84832e42465c8058e6321a603748b193cf0b4e5354a41500ba27224349e786df201650d4b0d56cfa06617bcb9893dd23ca257421393372ed24aa4384966f129a0a5426496cf0436087c72881e903223f4aab1d03312ba393c99b85ef2ac65cc49ee9687206644e421397690bde400c1fc83e507da25543ec954325a656fc4a682951d564224a528fdf0326243495c86c6aa8740cc89c91e52ed217bc87590a11e221244a1192b903263f7ca238221052a5ea425b91bf129a550c834500388d24f548c595bf1d7a253414a9002aac7257472797692ac60fec9ea4e4fa0665da42f794671c9e450c9f78427266e25741fd934726aa41dc7a18fdf27aa130c10d52bfa1d60fec9ea53ef9c9e40cc99b97690bde450cb9893dd084e25749a380f701e24ef4973894d052a4d048da4e4fa1d65f4a860d337084e430299bd0330486091487c50c1a06644e4875973121824cdc4a6829512ba2434b3e8fdf0436087c72781e9286a4fbab98d033053657ecb988949257e5094122895d2e0e4a5c4a190df1e223f0c85c90b12b61509681982450ada250c0c79424a57f40cc4a492bf1e5e43acaf74f2f9e5e109c4ae829b048a46d4819880b1d0a56044ab4f2f92ba0fec81995fb048a3cbc2fa92010e525ef44a1903312aa41d4b4e4f2fa0662554900895d2bf6091414d8427129256041fd89571e5e5a7c8a181cd229a48ec23793d49e5f43ac9ea55edabda40caad8d2011e8744e48cd8f432b623cbc9c7506380a60cdcb0255cda57e40cab98d0332bf65cc44869143048a)) (q (ReplayFast.packedGroup 6 0x120c1cc8395129250ec9de9141201e4cfc31594b7289a06740d191d1019e5314b3b92fd2d9e3b4a77dcf4526be45848739035129a24f477d94a6a3e740cc0b68f4526be4584873905b12ae42bc49e959d29ca252c81a894d047a011c8f98f0d1d1a0e1c1c5958d11aa3de49908918a1cf40cca72894b02da40d47a2935f22c208f4873939d23b24a649a4895f12925144b4b89331f9a5354a8e88092b86255c48c83b1216a222444291cb1286063c02396012cce4b24a429630a39740cc4af8933123222144aa9451101253548d68949129a472ca2592d122b6217c7bc8f3d1e5242928e5d03312be24cc48c9451101225249be91cb0d4e3ff47bc9320a2a707340eb819d25f9539681a894d1e8a252434f93bca06b3d149af823d206a252ca729033047a45849af8f45206a252c8a989550802450c14789452b3a560c9ca96af2c42255c7fc89432d764dfcbc38f4320de582281ad033051e40d4150816d2d8a4e6a8a9d03322a63d148b09143051e4d7c11e94e5128a5674ac193952a465884be1911b216a4b0448854e5a06625247a2916122860a3c9af823d02da4b1487394e522be4acc94c82a32b1e416c74291d52492257cb6f8f0d12ae3e1491b88852b32250c8ad8f991f3e079cb7b9141118e5d948575153a0663d148b09143051e4d7c11e9153128a05b496290e729ca457c94c82a320b63a148ea924912be255c91b90b5110a56647cf81e72a663fcc7ef9751128658548578f0d2282456cbb2d4b7204a4f4a8a9d0331e8a4584147935f047a5674ac189e121ce4e548a9962112be56bcbb28948af8740cc4a297c326fe250c9aa85172de2073475d822707ea421a7a2d0eb2fa5562e8199139258215fcac5535f87f6549c9af828f129a25247a2869f27793d16819958907f608f44a58f4520564bd475f502ba0664d7c4a58f4507f608f4ab49589039a07544ab902b23d24e7412d918aa3d3252c9af956907f645844ab828f129a49c493e895ea05744e4819828f129a255440589492c4205b49e79683128a250cae5902a9e8b252c1fd8f450906462a7a2d033227245847a2956912ae202c9af8949277a508c8f497af051e2534353979f1d7e25549d08f991ece368c9a7968f196e3f6419b8e6f2e9a1aa44a5958919c6359c6198bf507f636ac6ec823d12be40e446a92712eaa244c63594971b922eac988933b2e864e74bac82ab055a40dcb0193bb27b23f7c11081ef23a23cc44b05603a06644e499a9603129651a460689572a4217043758b9527fa5c9cb9491f9260a1d3c462975d245d4ff6ae5919304be462a81bd139266a40cc353880b2f3e3e64b01928f181a44bc9388c6b262640dca9093fd2086252ca348fcf2e7a300c88f93191f7632bc662930311aa244c3548b6d271e4f3cb41877d0b5e1baca2c8ccf172a489c66d8ba12cd24c2c5c28c01173a43bc7d4912b17fa411c99c8cab26663304bb696f528664fcc6ac8d5b071646caba1d13912aa58840b6938f279e25143c095cb2e8547a64a59161216a1064211956d122647a49a489f72f5a257a7a2d35f07f63d147e6895f2e72475c4a582af090625249de91c3231a47a2831d033100224fc9de86ef122d475e9af828f129a252434f93bc9e8b0feca934fcda066200449a9754a6bf0fec11e935f1f92255a9afc3fb26be064cb7193d4a6bf40cc1fd823d26be58847e693950bde48047a2895523ae48bc0ea968f1291475e819823d07f64d7cb108fcd272a48048eb91610bde3d144aa90632ad21ca476d92832822478c19c90a31cca59b4152895f129a4afc9384e65a06639944b09593216a108c89e970522ed428e81983fb2a4e44d28f1c3fb212e549cab651d7864e0eb47388464a82300f47029384a5070fec7619252a6bf40cc89c880b07f608f4b4196eb271e250c7ef935f2506251491791771d86494aa6fd0eb12254a0e4a49033227208f4405938f2bda42d4b758fdf2d06250c9af83fb2506537c8b1941123ae478c0b690a31dea25528ebd13920660fec11e916329be5a0c4a1880b271e57b4b758fdf26be5044bf092832532475c9ca90f9126e1c9c4af9723054e252c4a6900125423a447c051d7a06644e411e880b271e57b485a82d1066625548738ef5a06644e48b096831286458c40583fb047a4fccbbf8ef52a4e244c7b091d72dad50461fd84552186504480189552b964c240f0894ca2c340cc11e973105364584b10913b128a4a548588427209e255c40591392bda4e3a827c3fb209d42c685896a5227240cc7aa894908de43acb9891612c4242c48b1931d227625149e2829b047a4e3ca3f8fdf2d0257b42998943083659ec70a894d2f36252c9199411880250427aad13920665cc48b096212162458c98e913b128a4f147aa9299053608f47ff938f28fe3f7cb4095ed0a665a444a19515085a106c91e91771c2a07944a4894d278e1a7c4a5968924672514b1089552b96400c91992970e6a4d8c28b8e4ea52f40cc4a295cb0b5e5b5a7ffd033101642c2b6bd6212dae41dc7ff90d9129542c64a4903312ae10c489d93c52e624584b108f55053608f48589297257a54549b7894b055e257c1b9893309925d9c48e88c125a95d9e44497672b314dbe819829b047a10c495e936f118246d29b7d7311eaa4a6414d823d26de5a244aa536fa2722514218977f06e6) (ReplayFast.packedGroup 6 0x9047e186250d22250c8f88427293200dcafe4fc3928a064c7e184c325a546de4a49563128a448c8db894aa51b1bf4381894b12be5a64946891ca7eb44f4b4d902122b65cc412093dd27ea59bc8f295bf1296257c7ef8193084e5c84a2382210986394ca1a96409ca7394c72c97aca27b5a6c8109563128a5cc41208949084e44f431289432a4a4f74afd93f52cde4794adf97212d4e53547ca89571fc6021c19695bb08ce460489b56a7a71e4e4435d86e71239549689e95252d364084b9889492d4e4fb4324951b2c3e252c9e1869f255a443c88295eaac3f4084ab18945227a2524b9896a727da1a449a1895725320904213955312aa546c32b86552c4218944a1969b23265aacb0f93532ade1cd493c934d1f5e4bbc8878f411e955a9e81095632c42252489e862512865a6c8f295bf0dfa1c0c7f1894b2d4e257a89ed0212ac62514120913d12860fecbde513da27a252481a90212d365cc41fd9527277a4d0c9ee86df237944f612090212ac625140c990b912aa109c4ab83fb2b0e5ef489e8942aa4b109c120915b03260a54111952503c23a2aa92c9490482456c0c990212ac62514b4d9525234e189c4ab8f95052a088c0f097312a4e247437488d50de64fb44af95bd0d2255c489f51a792ae469c85c97bd12aa250cac3913caa4b064c1208295044607a40f0827d04f20a044a497a1128640d41b984c908de5494a9c569b8326456c1208949129a0a54b4d846f097e422475097a1128618948d381d51d86494a750c9490482456c8109563128a253414a969b21d611bc25f819321123a8496d8e9f1f6612e4b9889571f2a4adc7bb869129c6405446891e51fa54b6e7508fb30326088ca7b83e5065a44fc4ab895f1f2a247446894e32fb15a6e9af894c9eef0a5411181e903c2469cbde8f7712865a6c4aa535f852a064c8ad8241084e088c0f08e8b27a93e6e4a292012ed23e6c9e7935f2d254086213819304824084a2384c32fa5408649e95690482109caa98955212e0ce489e894312ae24dc4af83fb2e72241c8ad89492cfa4d4c4a2873b008e5f4c74e81d909864084111515b8482456c33d92db12ae5acc49e9568ad6709048ad867b25b6255c82897312686419a96dc9491f2a59f496d8944a2b74144b98915b20ce58841fd95272e3d456e82897310482252449f893d126e240c4af93bf26f65e542138fe9206a25144a1915b27b64794b598fdf26fa42444ab8fc92b760cb41f293ff076646040238ea31faa47eab59c6812c6a1b744a684a52d65456e4a489032f924deab59c2952d654d0eb109299268555f622c957c9de74a6449f9032aab30fec9ea527b92be49ec248913e9f873f7c7e195589ea30e444b056b1ad623d42819c243048a419a7e8c94f20a2419a99ad3351fa240ca8a0d141206552e6a5c9032a6834d04819571fae3e40caaced59d20653aa699a8ea89f873f0c81950ada15a40ca89cd1391de55a76b4e90329e6b3cd48195681ad0240ca7cdd1391f3551fe89c947ead0744e4b4154bba27252eabe5d3352f95541e9a09032ad375a6c81954bda97a40ca998d033266a4cc288ed033266a4472b4fd69f20655276a4e9032a35346a4819513da27a40cab32d66520655abeb579032a0874cd48215135a26a40cab47d68f20655e6ebcd9032add744e4b754fdb9fb640caabad575206559f689c967cab1356248195685a2725a12956d2ad20655a4eb499032ac27584c81955cfab9e40caa36d46d2065533ea679032a56f4adc8195143a28640ca96ed2dd2065474e8e99032a33345048195163a272458a887d139221d44168829032a4fb14a481953cfa2724f3a9ddd13927754df62999032ad6320248194f95901640caa8ec52d206545f62b89032a53317d481955af8b9a40ca8d6c5c920655b6e2f99032ae5b17a481950e78bde40ca81ac56d20654fc689c93f09fdb44e47f64f458b8240ca9afc5af206546f689c91bca72344e49c8538fa2724e3aae6c9492b9a4d7a8b0d35f2b9a252279bd033031e3cdc4a1535fa0664d7c8b08f45206a253487389452e5a5b6c49991ad2b5e2354a5396af123253544ab90b5110a2524bcd894b25322554200832922fa54741d989432c423e5441096b126fa1a9c99088c524fa46629bec94926fa4b4493e9506ad63252444b96b122b53e56819913912ae0ca4bcd894b101253547ca94a31f4e3f7cbc191c0a53340cc81a894d1e8a25249af91612db624cca5388092b5e4a647ca86a927794a66819823d22c2439c4a28f4526be5b6c49996af206a2534a5394d511aa246485a88892f36252cace9299273a58840b8815b22a61f64a2a515392ae4d5428585171286063cb7890d922a6075cbaf832523a14a668199035129a439c4a28f452f36252c4a4935f22c25b6c49988d512322214a5388092b5e46b411e9299055e4aec95191070d521a9c7ca932122b6217cb1188c527694a8e89c9033206a253487389451e8a5e6c4a59299129245849af96db1266529c40488d525465614bbf56dba06640d44a690e7128a257c7a2979b2782252a795d03322723cacb6d572da066458411e880112765024a53979b12be252cb9683a722f5439e81a894d1e8a458487394e520c64d82a72d0331e8a4d7c8b090e720b6255c7cf91432b3a53944a5816d206a253411e90af23e6250c77d895f2002))) (q (q (ReplayFast.packedGroup 6 0x4b9c4a696f12e554c6e5b281b116c54fee9fd904316da44745c18ba32636415cbb85033a0662574ab189452b9a00f412083fb1e6e076470297cf12be491c94c906727aa4e0432c8fe92dc5491e9ee83fb0482388c70e8e211c4e251401e81d9248e06bcb9c8f97084611a47008e0527aa494c9c0952728223ac426b8fe922825884a5d93ccaf9f558cbe7962127093cde4a48f3721be39e2819c95d1292558c4a297bd007a09044a19347206a437c73c57bd84820fecbde53dda7ba2572b6cc0e52db14f7649e8e7927ba558c4a2803d129240ccae69687296a437c9a353ddaac625149ee895f2c42440c066969b2c424a64aff83fb12ae549c82d53dda3f6255449c9563128a4f74b109299220603647028dfb12964abc1fd955aa55f24e4ab1916b1fd21a4443392af2556581419c832d256a22f2881c945007a4e129eec9392ac625144a48e271c42387471290332b9a5a1c9ee97cf23ca252c01e9265035252d40eb9103284639b28fdc94923f6255ca7f96e712ba251490083f912ba5da48b1956327aa43ac9de94232e6224dc49f895f09061204199894b2fc2482c26c84cb09ae25348c383b31cf6474ab98d0eb22c6558c4f4893920b6257cb9884710906120493993db1296479495497a9297953fe4ae91fb12ae2524a7f976921ce5a0c4a183f9129253fca86833321ce5da4ab1803f2c164f54875900d0326567449b96f12fc2257c26b963d01e64044759800d2215543649f9562a9ff00fc4a4895d29fe1004a86941127aa437c12081d8a79319349e492ed2315517eb4d8dd8a9ff53fcb10945ea9975a6c4ae545f929247ec4ab893d1f2a2574b42960b128609041fc83331c4238747118e2728be491c91754ffac4251cc0b691fb12ae2574b4d8f9527ba3f441fc94ff22c64e3ca93956d2e924dec37394caa9ff25241fc91fb12ae3e54b428943007e3fa49c08e05245d532e9f5894ca96b3fa479b94b5270147ee12091fb0852532a8fdc93d12ba558c4a2803f23f61004a7f941128e642e4a939142a3f747ec3489563128a00fc19497192b9a513c94c9604a3f710a4aa994731de647ecab18945007e3e4a8fdd1fb08520ccc49b893f127a25744af963d2bae585c8a4957d21d646644a1803b24ce56ca8fdd1fb2e2624fc7705713a3f6558c4a29713253240cc9788429297225748a490590d22513c7ed91e52c164b14a9484d72eaa257a8fdd62108520ccc8fd894305ca021c18d8e0328e656d4b438eb72a9e554476683ef2c0e3e5a701c94308520ccc04382e5063625744a1808700760b94214833307f20c241808e03279a493c766893d2c2d47ee8cc90eb12ba0fe49ea5607a49e581a8d9c9490c5640d49bd50fb876243ec8d952c988fe0fa492951c7928a250c02391c72c024b248fd522dac424a649164f1f8dca3c7c337513fa86a44fab4dd7312d3624148fe888f1fa24d0c4ab51fdad362414b98824123fa4d0c83388b307f63f228fed1fd12ae5a6c4438295129a131c2618905121623f4b98824107f658641fd8949093e56fc9ee97c923523c3426b964b1ece48a28fed69b121625248fe8943206a46649bd8193296e0fecbec846f2fa552deb4d890b129247f44a1903526f6064c8cc89052ac6251485a8241121e46d4b109299296e4c9c4aa82230436382c7b88f0d11fa4c84b4e8fb306e63e7c85783ab06223a748439453129a5104b2390251d8e3de28fed69b120a558c4a2890b048247f48a18047268d47f68fe846f07da4f528fec2412d3642d48fe89052ac6251447e973112923c440c98f71211a1874038807b010e255cb258fb3210e514c4a6944112963b1c9ee96652c42464cb55964924c93b1e8f295bf0e063b1c4af8e531f2d3c46b4d890b048242d47888957010e450c10d4f119e225a6c4829563128a242c4a493bf048242d48fe9731110e4ba4b1096f927ba43944a597bb231e127c8df91c301b23904a7b8e5f064e4c7a872d7312d3624144a493dd12164efca11890f216a090487252e9ad362414ab1890b26f63fa4b8050e5a1a25f3c87292e92fca3f4a788d69b1292242c9df94231e2212e4120969b216a47f44829563128a243cb9889492c4205acb7c81592d0e41a40f081e7294a49ecb0c97cf2186527c4a580d9220541a69ee894d20d256fc861974a9e235a6c482956312164dec7f49700ad372524b4d97d31e225f244a4969b2fa63c4481a894321d65e544a29065097e130c8ad973104823af449e944f20ce4f748c2914312ae469c78592b69d7b5f4c4a4969b1e2240d44a190eb2f2a251483297311d7a2534867894b2d9a5cea75ed15b04825f4c25f84c312925a6c7889035128647f4832846f2e6207840f49087286a586489f90c31d7a257c49b97cf27ba522c4a554a587ca0fb4a52573b92965cec4af848327ba381c370891d1f2a255c7f193b729b95a6e8ad82411292064cb4d913d1fbe4fd48d68f4522465afcbce88fb26be4962b5fd6bf12be09048ad8193227a3f7c89193f5253256bc8d696212d3640844a596412d3259848db93bcad7f09048ad8193227a3f7c89193f52b5e3d14b4d90211292235448e935f0d6e5afab20d6412a4e257c46a891ca247130c25f821aacc30b0c241969b227a4fd4ad790211292558c4a292992d32247446a92872cc246b4b1091232e624a349f6819322b6) (ReplayFast.packedGroup 6 0x4b7484b893712924f044a5869f08ae4b7449b93c1257e1c7492986512861425e96e895d13d2425aa6ad68512864b744f4905104825354b4d8429010e5ef44a6972b032e06341968f9527fd5ef696e969b08525a144a1871d20a2252412097bd0d3e2404868979d2f42573abded2dd129624dc9e0569b9f2a255ab42d2dd257e450448092dd13d2257439189492d0a55a44ab4edd929a30d4a4a8edca5bb4b748758e78a5bb4b74b4d895cab9b257495f95cd129d4afe4ae92bf04824fcc5bd97bd128a2b348369201266e2eac8a1894917ea5da494793bd12ba0feca2f95cd18d259bcb66893f2d8624f44af8d672ad25ce488c914712ae55b4b418f952c1a250c75f90b50846244ca1f90a7250e4f3c4a58c0b2f82253491c912f2e7a4feca4a911d2626300c8238fa9223e2ff498c93391f764cc498b97d12eda32b4a1793352f023fac97d8fd31d6a005415f82c12cbd3afe4ae97bd128a4cdc49e956912ae3e544a4956d2ed2450c900906d04823afca918955129a572c83b566fad362572bdec95d04825ef44a48943206a59bcb8496212702252481a893d2d0655fc4ab538188524e02b84d66f12925ef44a19035277a508c8a1970912aa5f4cb718241268e46cc1fd925327aa257c9e095d112965e7435193eb297e10a44ab9341127a54749cf90aca7d7253412093eb26a959beb4d92dca6ab4d544aa82412cde4e7c747846912ae22d445788b90e723d94b5b539f89b2135c2659187076239f4a6a8e7b2cfa4e7a9ead69b2d9b24dc96e53c1a782257a940c33700f64a0283bd077268d5b0e49e89372d8559f6b3e8948a2c345844a795cd12b945868b0969b12b945868b096ccaadb439cab656cd929e5b349ea5523929259f49f59522a7ab4b74875895d07f64f52786d37d1f2a4e42ab6d76922c559be41b8831271d3f46ac4972aa5bb09044ae83fb25ba3f448a1966f129a55b4b958f0d2d5e255cb008943233207547e8966f129a55b48b0894f1de63a3c73395631ce242bcb1094baaac73f4403b9161129e25249de94232cde2534ab68ef32ac625149f994c5263e52e485794091c9639148c34f0d9fa259bc4a6956d22c2253c4ae894925ba4dec9f591432e564ef4a118ef31e1a3cd44db9563128a4fccab4955307f6255c4aa846308d2561c7ca9749064e0cdca0489111f0a4e3c89c93bb2c965884b968f611ece4fb44a1968f0e725a7c9dc8e67231639e477292ed2aae047c70693e50b76479426c85bd27a6506c7919026aaaf118c19b832708d22534aab93f10236024c9f2940d057257f4ab38ea71cf6407a9f6c3fb129e4fcc4a680712f7a48bc32c8e6727da25848f2811b230d4b76ab1894512ba45844a789491fa2450c9f9956d2cde253496e903528e6250cb9580712c020fec2318469245e0c9c733931e9e6b25748b0894f12923f448a1956d2cde253479a89572ad23e7caba92dd2f9251cca27953303993e7e7e89161129e55b4b37894d1f3e3bce77996149f3f3f444ae8f3512ae55a4ab189451f3e45844a7914327e655b4b37894d065a09041fd95172e56088c74781dd1cd65354a8383b31ce24c7a735d56d2cde25347e89517065a45844a78949277a508c9f99409122239ac8da88b32c424fb41d583ad23ca0db47a894bc9e6b558c4a2895d22c2253c4a48fd122864fccab6966f129a3e54b578f3528123e14ab482411d360fecb9582232bda5944231846903ce0c9c19b931f12c24b7478693bd2c2a4eec7cc942302363ecc7b391872bfa391c2269193089e501c9f855fd858257f28b0d5cd12b9558eab1894f22c22572707c94f22c2257298bd3171c1e5b1c657566facde253cae6895cacdf2574b37894924e2252cbe4979ca4e349c4ab1966f25325b6cb969621129257348a197c92e3e4ef4ab491ab20e2529c857922d238e2554968885f2682245c37086ef27da4eec278927d09ea3c849b288b11221529e4af88d5294e246444296b0a4e3255c93893c112bd59be4ae95cd2cde473c4a593c112bd4f3e9e786ef27795856b0a93eb26f53f467e895cd12b93f464a7895d1fa244d44ab951b2ada0cb48ea90969ea33d44193838d07594e06b418956a7e7532c9f993811ace40cc4a493dd23f625547138e231c3a38946ec89371b92257cbc991191c42251490097690a2e4dfc3ec87df293a524ca2c8f9b129a30d4a4a894523f62554900903312925da4bbf96d915662b3449b895f12ba2fd4ae6906d18d22eac98d97ca9f3725244a2976924023e6c79589012a6e5a4aa49c94524022524bb4895d2d0655a44ab4e21848238828afc93712be05b48af4e21a06624dc4af895d27e64e044a493dd23f625547138e231c423874a4983fb2fa600f496489572e7243acab2968f2332491c0ec90e72ed2380493096f11d624f329f9d3dd23f62554120895d29260fec4ab8f9527e65ef4a9390ad12854fce7ca93dd206624dc4af895d07f65ce4120894923f625547138e231c4238744a2920120da5da49f9947f2cfa5dfc4a18fdf2d0200e40eb90d924c2252c211958b2e562532a93c3fb0482389c7118e211c3a5f4caab90eb22854e0649f9033aac62514819894b2702549c9329572a7030fec4ae5265aac625144a49033129638847128e1d1c4e4994ab69199128600dc8c99381295e5c647f4946725361c6c121895d277a)) (q (ReplayFast.packedGroup 5 0x5e6e87589452f3645844a5537ba1d65f4c9bd89452f3645844a5537ba6f6425cbe9952b0dfa4f044a557d3afa65734b758949206a250cbb48fe92e015736b7595cd22be4b744a4903512865da44a2894d04824fcc9bd895f2996257449e956912ae3e548be95892df65f54b958071263e0fec79256fba1d6257496e937b12925da44a2893d12be05ac0ac90972df640d44a18fe927e642d420c8423042a244c9438fd3275a11142238961002655d480853ada6f6425cb7d8241275a41f41d1849108c945f696e89492dd645f481a9769128a57348af94cb129a24f4b10937b12be43ac4ae956912ae3e540b58159212e5bec4a1824127e641fc7ef807112fa4e4474d94a5216a108c1008913250e3f4c9f491f7299e3fd473d965b12c20c9c1d954a5ac424dec4af894904824fcca5297d51e4a4c7a8afd4cb25ba252431197d321d65bacbb48945129a425c12096cd12ba24f48af93c11296523cbe493db26fa55a44ab537dad9a425c7ca888f26fa3c34340963512263b8c7b08f8f1e3e50648d857c9af922522b75d2dd127a257496e8949257e5baca2f962b175624dcb61895f278239e487597252dc64ef4a11962124024b74120894325021ca46348c3518162fd44a694951296439ca36904320922e849858c0121de44ac823928f1fba300c8999313223e4c647dd9317257e48d45b6871f1ace0fec9e490fb2e02451c92991932ba239ec05c8e7d1d0e035cb0992151cea461cbb682bf1dba51649138ea8ac574804120962b1cf15bae96e893d2dd652ec4ae94cb212e25349bd895f218e0904be990eb28ce5324ab4972b12ae42d42118f9522c6407c48983b3250e44c2b75d2dd127a2574ab4937b12be0e3c96e893d1292532c4ae9097129a431c12093f312ae5bac7ca968322c64e3c4a18fdf20fe26dcac48221216a106421196951fa65f4c875901f277a508c8c3811f23a63a0473f936d2796395c7fa965b066e38b41d556959f2a532c94384cd2d2a244a83fc95d12be090483f94cd1d323a7c89f8fd3286a42d494394dea03f25344a490eb1cf6407c9de891308f6508c943940b230e04847f6537b926e4b7284bd2dd212e108c20c893712be25749bd92c91f2d4dee96e894926f65da44a28fe913d224dc4af895d2d0a250c12093f3031a0fec023922f2e02451c72b819b202201c498f5435a86a25729bdd37b21d65f4a9bdd2bf0cb24deaa1ad4351ce5425e96e824112ba27a484b83fb08d1425e96e89e9212e2534120893712be5f54a6a96851286414439193f3088e3f447ef80712de201ecb3e89611fd225140ac9700a12f4b74120895d13d2425c1fd8468a12f) (ReplayFast.packedGroup 1 0xe0f25ba24fc95f955912b94afe4a492bf2fa643ac8a0894326f65e6ca65894b24165ba4023916aa99743aca6596cd2781))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110000000000000100020002010000000110220000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110000000000000100020002010000000110220000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110000000000000100020002010000000110220000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [41, 45, 52, 56, 88, 97, 113, 128, 184, 188, 248, 253] 0x2100000000000000110000000000000100020002010000000110220000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

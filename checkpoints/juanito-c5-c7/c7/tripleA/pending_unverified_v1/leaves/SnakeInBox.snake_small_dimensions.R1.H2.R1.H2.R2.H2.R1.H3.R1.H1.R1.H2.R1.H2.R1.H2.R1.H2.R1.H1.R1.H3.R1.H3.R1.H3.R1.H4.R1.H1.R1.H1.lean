import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x13225c0c817)) (.fork (leaf 0x3105209411822042882) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd259d244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x124e42482)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xb956b2d4)) (.fork (leaf 0x1422744d81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10ce12422)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1288a0)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x105177) (leaf 0x13ae6e280)) (leaf 0x2023fc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1a2334648c5)) (.fork (leaf 0x13a25449885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x131832)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdb5af24a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13d8ca)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc458123c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x11862926c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xefdd8256)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1468dc)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 2 5 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x15a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x12f82e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd65a5348)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11d88a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x112e1e26a)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x144e82286)) (leaf 0x2023fc7e8f9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x11a884)) (.fork (leaf 0x14226444819) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x108e0a264)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xdf5b736c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x133e604be)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xcbd90240)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11ee3646a)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf4de2258)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1566a5290)) (leaf 0x3a05406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 47 4 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x19231c24847)) (.fork (leaf 0x15222442809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd45a1340)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13b846)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xbbd70238)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10f617268)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x142854)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xb0559232)) (.fork (leaf 0x16e2644b893) (leaf 0x17d6f32a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x106605408)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdd5b324a)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x13165b27a)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x13606c0980b) (leaf 0xc8589310)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11be3026e)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf1ddc3b6)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x15369f28e)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 27 2 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 46 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d232454889)) (.fork (leaf 0x1a625c4a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x130830)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd8daa352)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12c6514a0)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11e80c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x114e22442)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xed5d3254)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x14968b288)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xb6d662ca)) (.fork (leaf 0x1762744d81b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10ae0e264)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12789e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x136e6627e)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcf597242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x121e3c272)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf6de625a)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x14621c41803) (leaf 0x15b6af55c)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 35 4 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(up h 65 [67, 81, 1] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1422741081d)) (.fork (leaf 0x15222443885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12e8ac)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x123816)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x126645274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x11c888)) (.fork (leaf 0x1422744a81d) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10de14426)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe65c5250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x10c177) (leaf 0x13de744e6)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x2023f47c8f5)) (.fork (leaf 0x16a2744a885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x105603404)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xdc5b124a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x13065927a)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xc6585308)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x119e2c26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf0dda3b2)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x150e9a28c)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 3 1 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 40 4 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 30 2 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 18 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0xf21d434865)) (.fork (leaf 0x19a2b446885) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfedf625e)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xd7da834e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13c848)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xbfd7823a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x113e2043e)) (leaf 0x20238450861))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x144858)) (leaf 0x2023f47c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb4d622c2)) (.fork (leaf 0x1762744d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x109e0c264)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe05b9370)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x134e624c2)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xcd593242)) (leaf 0x1d22e4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe3846e)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf5de4258)) (leaf 0x19231c44849)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x157ea8290)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [82, 92, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xe21b42884d)) (.fork (leaf 0x13623c4688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd55a3344)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xbcd722e2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11161b268)) (leaf 0x2023846f861))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1298a2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14267d284)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0xb255d2b8)) (.fork (leaf 0x16e27c4b817) (leaf 0x180efa2a8))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10760740c)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xde5b524c)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x132e5e27c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc9d8c240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11de34270)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf3de0258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x1546a128e)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 59 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 37 3 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 46 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1722dc548a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x107151) (leaf 0x1025fd260)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0xd9dac356)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xc2d7e23c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11662526c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xee5d53a8)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x14be9028a)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb7d68236)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10be10266)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe35bf24e)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x140850)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd0d9a244)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13a844)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf7de83ce)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15e6b5294)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 2 2 (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18e23c44887) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf95eb3d4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd2d9e244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x125e44274)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xba56d2d8)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b7))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10d613424)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe5dc4250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x108177) (leaf 0x13be70280)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x13a2644a885) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba15429815) (leaf 0x104e02262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x10716f) (leaf 0x12fe5827a)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc4d82302)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x10915f) (leaf 0x13783e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf05d93b0)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14fe9828c)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 2 7 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1ce38c33863)) (.fork (leaf 0x15a27446885) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfddf425e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xd75a7248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12a64d276)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xbed7623a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x10315d) (leaf 0x11361f43c)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x145e84286)) (leaf 0x2023fc7e8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb4561234)) (.fork (leaf 0x1b22844c819) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10960b264)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdfdb836e)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1346614c0)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x121892)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11f63746c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xf55e3258)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1576a7290)) (leaf 0x6a0940a805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 47 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x19a32c2684b)) (.fork (leaf 0x1922a44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xfbdf025c)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd4da2342)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x128649276)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbc571238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x110619268)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14167b284)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb155b2b4)) (.fork (leaf 0x16e25c49887) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x106e0640a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x12681c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x13e84c)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x120890)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1388c0)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x12c828)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x153ea028e)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 34 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 41 4 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1722dc4c897)) (.fork (leaf 0x1a625449883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1015fb260)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd95ab354)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12ce524a2)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc1d7c23c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x115623444)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xeddd43a6)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14585a)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11b886)) (.fork (leaf 0x17627c4d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe25bd24e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x137e6827e)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x122894)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf75e73cc)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x11a22442883) (leaf 0x14a8e4)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 35 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 5 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(prev h 17 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 2 1 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 66 [65, 68, 70] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x15229c14827)) (.fork (leaf 0x15226444885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfadee25c)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd3da0246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x126e46274)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbb56f238)) (.fork (leaf 0x13a2544681d) (leaf 0x2bf))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x13ee764ea)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x119802)) (.fork (leaf 0x13a25442815) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x105e04406)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdcdb224a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x130e5a27a)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc758730c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11ae2e26e)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf15db3b4)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1478de)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 3 2 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x13a25446885)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xffdf825e)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xd85a9350)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12be50278)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc0d7a2f2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x114621440)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xecdd2254)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x148689288)) (leaf 0x2023f4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xb5d642c6)) (.fork (leaf 0x1762744d88b) (leaf 0x188709610))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x10a60d264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f8ce)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xce595242)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x120e3a272)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12d82a)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x15a6ad558)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 43 4 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x19626c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfcdf225c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd5da4346)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1e234458871)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xbdd742e6)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13583a)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xe95cb252)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x143856)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xb355f2bc)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1328b4)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xdedb636a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13365f4bc)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xcad8e240)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11e635270)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0xf45e1258)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x148860)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 47 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1a626c49883) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1035ff260)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12589a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x12de544a6)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc3d8023c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x11762726c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x12b826)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14ce9228a)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb85692d0)) (.fork (leaf 0x1422744d895) (leaf 0x158900))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10c611420)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe45c124e)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x139e6c280)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xd1d9c244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x124641274)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xf85e93d0)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x14b866)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 44 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 2 3 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x14226410819)) (.fork (leaf 0x12e23c44887) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf95eb25a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd259d338)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x125643274)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb9d6c2d6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x2b5))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10d613266)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe55c3250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13b66f280)) (leaf 0x2023fc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1c2364688c9)) (.fork (leaf 0x16a2744a893) (leaf 0x152874))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xdb5af35c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12f65727a)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xc4581300)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x10815f) (leaf 0x118e2a26c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf05d9256)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x14f69728c)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 2 6 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 39 6 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ca38c32863)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f8ae)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x124898)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xbe57523a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x11361f26a)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xeadce252)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x145683286)) (leaf 0x2023fc7e8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xb3d60234)) (.fork (leaf 0x1722844c819) (leaf 0x1847012aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x108e0a412)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdfdb824c)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13466127c)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121812)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11f637270)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf4de23c2)) (leaf 0x1a232463849)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x156ea6290)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 60 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 19 5 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xf21a42c849)) (.fork (leaf 0x1922a448889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfb5ef3dc)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd4da2246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13b8c6)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10fe18268)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1428d4)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x106e06262)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdd5b3364)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x120810)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c63126e)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf25dd3b8)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x15369f53c)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 12 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(prev h 46 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1da3345688d)) (.fork (leaf 0x1a626c4a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe218428811) (leaf 0x1308b0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12ce52278)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x11e88c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11562326a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xeddd4254)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x149e8c288)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x11b806)) (.fork (leaf 0x1b62744d81b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x10ae0e41a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe1dbc24e)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13766727e)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x122814)) (leaf 0x1722a444829)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12263d272)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xf75e725a)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14a864)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [92, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c628c31823)) (.fork (leaf 0x1922a444887) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfa5ed25c)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x123896)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x126645488)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbad6e238)) (.fork (leaf 0x1422744681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13e6754e8)) (leaf 0x1fe3ec6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1aa2744a885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x105e04262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xdc5b1360)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x1306594b0)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xc6d8630a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x11a62d26e)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf15db256)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14785e)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 21 2 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 33 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 3 1 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 30 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19231444885)) (.fork (leaf 0x15a2344280d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f725e)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd85a9248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13c8c8)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc057923a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11462126a)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xec5d1254)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8)) (leaf 0x2023f4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb55632c4)) (.fork (leaf 0x13a26c4981b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x109e0c416)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe0dba24c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13f84e)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcdd94242)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x139842)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf5de43c6)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x157ea854e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 28 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 19 7 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15626c4788b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd5da4246)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x128e4a492)) (leaf 0x2023c458871)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbd5732e4)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x111e1c268)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe8dca252)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x142e7e284)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x16e25c43817) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x132834)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xdedb624c)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x13365f27c)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xca58d240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11de34466)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xf3de03be)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1fe1fc2f83f) (leaf 0x1546a1540)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 63 [47, 31, 127] (by decide)),(prev h 46 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1a625c49883) (leaf 0x151872))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x102dfe260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x12581a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12de54278)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xc357f2fc)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x116e2626c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xeedd63aa)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c69128a)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb8569236)) (.fork (leaf 0x11519b) (leaf 0x158880))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10c611266)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1408d0)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd159b244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13a8c4)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf85e925a)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x15eeb6294)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 44 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 2 3 (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x820f41081d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x14c868))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12e82c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd2d9e33a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x125e44486)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11c808)) (.fork (leaf 0x1422744a88d) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10de14266)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe5dc4386)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x10a177) (leaf 0x13be704de)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x2023fc708df)) (.fork (leaf 0x1aa2744c895) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xdbdb035e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12fe584ae)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc5d84306)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1378be)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf0dda256)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x15069928c)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 3 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 26 6 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 45 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1d638c35863)) (.fork (leaf 0x19a27446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfe5f525e)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x12a64d498)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xbf57723a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x113e2026a)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12a824)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x146685286)) (leaf 0x2023fc788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0xb45612c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc216424819) (leaf 0x10960b414)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xe05b924c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x134e6227c)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xccd92242)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11fe38270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf55e33c4)) (leaf 0x1b232463849)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1576a754c)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 19 6 (by decide))⟩,(up h 100 [99, 108, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 47 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc21742884d)) (.fork (leaf 0x1922a444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd55a3246)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x128649490)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbc5712e0)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x110e1a268)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x129822)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x141e7c284)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16e25c49817) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x107607262)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12689c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x13e8cc)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc958b240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11d633270)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf35df258)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x153ea053e)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(prev h 46 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1622b4548a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x101dfc260)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd9dac248)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x12d653278)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc257d23c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1368bc)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xee5d5254)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1458da)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb7567236)) (.fork (leaf 0x17626c4581b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1338b6)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe2dbe24e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13866927e)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd0599244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12363f272)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x15deb4294)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x820fc1e83b)) (.fork (leaf 0x1922a444885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd45a1246)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x126e4648a)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbb56f2dc)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134838)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13f6774ec)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x119882)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdcdb2362)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x130e5a4b2)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc7d8830e)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11b62f26e)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf1ddc256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x152e9e28e)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 33 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 3 2 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 46 4 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1722a44c889)) (.fork (leaf 0x15a2744680d) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1005f925e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xd8daa248)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12c651278)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xc157b2f4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x114e2226a)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xecdd23a2)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xb65652c8)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf216424819) (leaf 0x10a60d418)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12781e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13666527e)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xced96242)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12163b272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12d8aa)) (leaf 0x1d232462849)) (.fork (.fork (leaf 0x14621441803) (leaf 0x15aeae55a)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 35 4 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2744688b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf23e2)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd65a5246)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12964b494)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11d80a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1358ba)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x11a804)) (.fork (leaf 0x1722644a819) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x108609264)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdf5b724c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x133e6027c)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcb58f240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11ee36270)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x19214424809) (leaf 0xf45e13c0)) (leaf 0x19231c62849)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1488e0)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 4, 100] (by decide)),(prev h 19 4 (by decide))⟩,(up h 100 [99, 98, 36] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 47 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x103e00260)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xdadae24a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13d84a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc3d802fe)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x117e2826c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x12b8a6)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x14d69328a)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1422744d88d) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10ce12266)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x128820)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x104177) (leaf 0x13a66d280)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd1d9c336)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x124e42274)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xba13425845) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14b8e6)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 2 4 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(bitC h 58 0 1 (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac3d94def9be237bc4d24df1932e36f44cc4def9bde37b46f4899312fe37e46f889331236247448488fd015223ca6f8cdb51bde37846f28c9d1bd2377c4c98df9132a25ec6fb8967129a37c445c88cb1bea236c47588fe9bf326044bf8803124537de4c0897f12aa20244ab4df59bc2379464e8ddf130225fc4a6894f127624f449789191be222e446588db11d623ec47988f501b211f43d84df1927a24ec4c0897f116222cc06d847f0f6137be6da8def12f936d64b78db512e137be6f78de91bda25ac4b6895512ae37c447e891d193625346f9c93b100a24f264dcc9b126537c64ab895511e61ffc47a4ded9bd237b44814de99bd2377c4764de99bd2327446e4de99bca37a44664def9bc237ba6f2cde11bca22ea6f0cde11bc6229a6f0cde11bd637744488893110e222443c886510be1f7c4304def9bde37946f48ded1bbe32744a98c9b1266254449e893b1176233446e88ed1206247447e88ff11e623d447588db119622e445888b301be120c3d84c9b9bda37846f18de51bd232746ef8d2f1936379c48088911236229c49a88bb122e233447e88dd11d937b66f68ddf11dd37b66f68c9d11bd37b66f48ded119d37a66f28de9117d37966f28de3115137966f08de5112d37866f58de110f537ae4398daf10e9379e6f389229bdf37bc6ef8c9d1bda37a46f18de5126e24e44918d2f1236326c48088ef11be233c45f88a9112a379e44387eb1111326e49188f30ffa23d2697c923121220044854def9bde37a46f68ddf193a378c6f0891f124224244858d2f115222fc46788df11de240448188f311da237446688bb114e326c43d88910156221a64dc873193621d2697cde51bc2225444b888910f634bc43a4def9bde377c64e8ded1bd2378c6f28de11bba241448388f311de237c46788bd117e22c44548895112e221c43e802310be21926f4cde31bd222aa6f1c89f1b6222826f7cddf1bde23c26efc8e31b7623926f7cc9d1bde238264ec8d31b6623526f7cded1bde23426f6cded1bd2230446188b11156227c64e88a09bdf37bc6f688c49bdf37bc6ef88ae9bdf37bc6f1889c9bdf37bc6f388849bdf37bc6f588709bdf3234645885c9bdb377c6f488ac9bbf378c6ef889a9bc7379c6f188829bcf37ac6f3886e9bd7322c644885a9bd3377c6f288989bbf378c6ef88809bc7379c6f1886c9bcf322464388589bcb377c6f0887e9bbf378c6ef886a9bc7321c64288569bc3377c6ee88689bbf321464188549bbb320c64088529baf375c6204ddb9bae30fa6eccc3d1baf1f1c61d4dcb9b962bda6eacdcb15e9374e6e58af29ba3372c5784dcf9b962bba6e6caed1b971ef45754dc98012209c0054dc7801220940054dc58012208c0054dc3800a207c0034dc1800a20740034dbf800a206c0034dbd8012202c0054dbb800a1fe40034db980021fdc0014db780021fd40014db580021fcc0014db380021fc40014db180021fb40014daf80021f9c0014dad8f921efc3ec4dab8f8e1ef43eb4da98f7e1f243ea4da78f7a1f1c3e94da58dde002a6d1c6ed00153686375800a9b3f1b4c0054d9d8da2002a6cdc6cf00153666366800a9b2f1b2c0054d958d8e002a6c9c6c500153646361800a9b1f002c36080089b1b002c35f80089b17002c35e80089b13002c35d80089b0f002c35c80089b0b19ac0034d838cd2001a6c0c667000d35fe33280069afb19340034d7b8c96001a6bcc649000d35de32380069aeb19140034d738c82001a6b8c63f000d35be31e80069adb18ec0034d6b800e18e40024d69800e18dc0024d67800e18d40024d65800e18cc0024d63800e18c40024d61800e18bc0024d5f8c2e000a6aec6150005356e30980029ab314c40014d578a5e000a6aac4b30015354e258800a9aa312bc0054d4f895a002a6a6c4ab0015352e24e80029a93126c0014d47887e001a6a2c43d000d350e21d80069a8310e40034d3f886e001a69ec435000d34ee21980069a7310c40034d37883a000a69ac41b000534ce20c80029a6310140014d2f8806000a696c317001134ae18a80089a530c4c0044d2786220022692c30f0011348e18680089a430c2c0044d1f85e6002268ec2f10011346e17780089a330bb40044d1785d6002268ac2e70011344e17280089a230b8c0044d0f85c20022686c2df0011342e00482dd0015342600482db0015341e00482d90015341600482d70015340e14280049a030a0c0024cff8502001267ec27f000933ee13e800499f309ec0024cf784f2001267ac277000933ce13a800499e309540024cef84a60012676c251000933ae127800499d309340024ce784960012672c2490009338e122800499c30014121800699bf0014120800699bb001411f800699b7001411e800699b3001411d800699af086c0004cd584320002669c2170001334610a8000999f084c0004ccd82860002665c1410001332609f8000998f04440044cc5821e0022661c10d001133060858008997f04240044cbd820e002265dc105001132e60818008996f03c40004cb581de0002659c0ed000132c603f8004995f01f40024cad80f60012655c079000932a603b8004994f01d40024ca580e60012651c00100e2000a650c00100de000a64fc05d0001327602d8000993701040004c99807e000264bc03d0001325601d8000992700e40004c91806e) (ReplayFast.packedGroup 6 0x31847e58fcd8ebe1ee27e5cc611e92317a7e4cc431f921f2c7598c449f93310c3928c449f5f31346278faf1f673d4c3e64faf9f5e3ecc3e54fc785321de27e2c14d02d93f0e7638e709f83350c6d44fbf80621f840174fbd95f216f457d4fbb96222c4c2ed85cf0fa13ee60198011001a1f3a784cf090a6e1eea7dbcdc31b513ed62a287b69f6731341bd8c4e9f6331d463b4faf989a3a046274fad8f9609ac1cc4fab83261ee27d4ccaf1b4d3d061148f409f4f36bc3e84d1786ca345c1b04fa58132091a7d1c9bd09b626fa7d0c4d70fa13e7e18183070f961ba43e04f8d855a3e327cec3f90f5d3e6e3e68f531f253e666f18dfa9f2f2e045828e63163a2d7c5998b489f2b1f2c135839a9f271e7c3e64f9184ca0b327c7caf90b8a2bea7c6c2571c053e2e22884531b513e2630887c29f0f1e6c3e64f859e523e0e04b87ae9f030dc41b5877a9eff189c3554f7d8f8608343f182109ef716643db4f79864a0c9c73c85229eef3c3424a4f75854e0aac6d34f738f6e20d42b54f7182e61ed27b7c7c50c3a3db633b86ae9ed71ed40428e6c9ed3031c0668da69ecf1ee40c78caf03253d960d687bb1ec7166c3db4f618b96174c78e4f5f8caa196c6d44f5d8f7603e40cd81c29eb7034c75e8da69eb31f143578d750d553d5e3d880e30ff603927aac7af07fe20ac1fd4f538e7e1eda7a8c12f02620ba27a7c26b0f953d3624c87b09e97020c0488da69e931d641db87cc9e8f0b4c3e24f4584161f0a7a1c0e90f613d0631287c29e7f02ec3ee80be9e7b0e6c41483989e770e643e54f39897a1eca79bc7b3097a148a79ac1910f713cce37e87b29e631f0c1058817041d3cbe32b86511b513cb63d88495105a124a795c7c50c4e1aaa794c0e10f613c9e6c78d8706763c7c3e64f258f7605140e44f238f661ec478a87d1092234d42924f218d561f1278fc7090e1e36b278ec46708da1f4278dc1a503913c663d88ec31b5211a424a4e8b899a3a2a78bcd490ce21f4278ac41f08421f42789c7b3085a3c4637e85229e1f189c31583609e1b12a425281c69e171f1435588470d653c260a5853703853c1e3d784270b760fe2782c1991e0706940e34f01844a0d8277fcec706cd3bf608a811f1d8d3bee3e2861b0ce21aca77ccec706d13bde3d787e3005e1eba773cee717453bd67738ba09dcb3b946004ef39dca300a778cee717493bbe7738ba69ddb3b946024eeb8f623ba623784929dcf2e746e08b9e9dcb2ff46e38bfe9dc706947104ea58a0a3a9275aceb517753b8675a8bb89dbf3ad45de4edd9d6a2efa76dcbcb05662f3276ccc250676309a686c36106ca34347634ed78e461c9476ac16b0f693b4e3d8848f092635cc69d8da89da31ec47618da908d21242767c4a909420302766cdc11b4d3b2e6e282e89d93340c6d34ec786620cac6d54ec58b1e1ee2761c443089e36a2760c7b30a4614ac6d18ea49d7f1ed41b5816a9d5b1f341ee8ead066236aa75ec47101ae1ee275dc6210d553ae63d985230a56368c37d8dac9d6f098412d8da69c431ee43db854b1c413ad65da8dc3176d3ace1b88eb18e5a1ed2757c7bb01fe070a756c3dd1a4a0f82755c6fd0ee93aa633a8da89d4f1e743e64ea589fa36b2751c06700c21f3a671cca51d3a338c1664ea1884e183a74fc04f08221eba74ece03059a33b46798da69d1b0bfc7464e9b8dfe0ca43e14e9985a63a5e40b8e029d2b0d9c40c83629d2735ec69c8da89d2335ec6d44e8f8cda36a2746c22f06c53a2e26c8dac9d13022c3d84e878db21b7c6d64e8589fe14246d64e838c5608d43e24e818e721eda73fc2a10d5618843e14e7d811605aa73dc299052a1ec473cc42d0f8539de35687c49ceb130425b8dac9ce70ea43b087cc9ce30f8c3e64e6f9b8e36aa736c1710f6939ae1f087cc9cd31eec0a381c89ccf31fc6474e079c0e2dda732ce0716e9398e7038b729cc3381c5b84e5f9c0e2dba702ce05145d39767028a2c9cb738145154e599c0a28a272bce05144d39567028a249bdf37bc4dd4df19be2268a729cdf1134139466f8899e9c9f37c44ce4e4d9be2266a6dacdb512f5392e6da89789c9336d44bb4e479b6a25d2722cdb512e537b66f689689c8737b44b34de99bd2252a720cde9129137966f289149c7f37944894e019c0223e271ece0111ed377e6ef88e89c77377c4734c9d993a236271ccc9d11ad37866f088c89bf737ec45b4e379bf622d26f1cde3114938d66f188a29bd737ac43c4e339bd621da6eecddd10cd38c66ee88649c5f32044284e2d8f921d8a715c7c90e5d38a63df860a9c4f1f242a94e258f8e0df2711c7bd03b538863e381569c3f05d43da4e1d806a1eba70dc4cb09aa36b270cc7bb0336071a70bc7b908de1d742c54e158f7e1ebc3e181d50b8d384e26884df1b5938463e086230c5a1f0c707c1cb03c13836391872502e1382e3ab87789c130cbc19a8daa9c0f2dac6dc8b6c9c0b28846db8a229c070b3c3e24c9b948205445214ded9bd2253c6f68c9a9bfb029c3db8da708ba36fc6d44de99bca37a46fe4ded9bd237b448e4de59c02379447d4de99bca37a447f4e0191e623d46ffc08d0f62113404987ae9bfb246449789311a5e244a6f2cde51bbe23aa6f2cde5193a236a6f2cde11bca232a6f0cdfb1bc222e26fdc8b1116637d66fa87b1085e1eca6fac06d0f5e)) (q (ReplayFast.packedGroup 6 0x38e671c8e44a01f257471cce39127d379e71c89429bcb37946f34e3f9c7e379a71cce3912493ebe4948e399c7224327ccce39122137ae6f58f98a0bf417c7cc4e6798f6399a81dcc7d1ccd38ce4268e32a01b213c7194dd79bae40326edcddb207537666ec8fae9baf375c8074ddb9bb640f26eccdd91f91406e80d9016a087410c81f4fd39fa63f3a80dd01b2031410e82190409fa73f4c7e8501ba0363bb2821d0431de53f4e7e98ee4a0372fc480d504397de410a7e9cbed1fa54086810901ca047408c80f4fd59faa411a824d049208940868108edca047408c76f4fd59faa3ad2824d0491dc140868108bb2a047408c5d84fd59faa2eba824d049175940868108eeea047408c7784fd59faa3b9a824d0491de940865c79020a0472e348114fd597163f52824cb892091373656b8dcca05340a4809502ba0564092816d02d204d4146828904ca0a7414c7eb504ba0962a84827505594f24152702ce052029397672e90349cb7396c81b4e599cb2416a72bce5720b93d8e7b18a0b1ca939364c18e4c9c8b25647224de19bc2380271cce391c7937866f08dde9c7338e471d4de19bc2327271cce39118e38dc4458e349c6738cc71788629f9b3d247e6510984d2441e7fb87c0a20b31e463d8e669cff0a6473f4e9d9d3a1f1283ec32520f93e966df8fa49f0b10b47c24fc59f8a1ed27fac4151fe93e367c687c49ea337147a84f3782963cda671cce30f8938463138e109f7f3efc3d74f3d9e7a1f2a782cf050f753bde77b8e1ca20736ec04051019b72087287fcdb100bd43f66e48318a1f7063c3dc50f983161ee287bc3dd0f9943d62c987b89b6f36dc29950f38a521eca878c5250f6543be29387b2a1db16d43dd50eb8b161ee2874c58d0f71439e10787c2a1cb078c3e050e3872e1f2a870c7990f99437e3cb87cca1bb12543d850db805a1eba86cc5910f71435e2b587b6a1ab12443d850d38d661f12868c6af0f89433e35a87c4a19b1ac43e24e259d023892865cdb90c3143266de84b49bfb027c6fe50c79b8e1b52862cdc10c9d430e2fc87c0a18336bc20350bf87be1f3285ec18d0f7142ee1f287cca17317fc3e050b79b8a1b2285ac16f0f6942ce0e287baa16307243dd50af873e1f2a856c39d0f9542ae0e187baa153071c3dd50a78a561eca852c4930f61428e24787b0a143125c3d8509f87fe1eba84ec3fd0f5d426e2b087b4a133039c3d85097841a1f0a84ac2cd0f89424e6df8246a1231aac3e2508f80661eba846c02b0f5d422e2fe87c0a11317dc3e050878bf61f02842c5f50f81420e2a587b69aa31ee46a78d510b2142066878daaa0ff1f143bc87870d6941f614a83c09eaf1ec41508f56a0f7089c1b05079813e41de04280bea0eb183c3e15073811e41c602680b8a0df189c38f4e739e9239cc3dc506d8f521c8c3ba506b8f86082c104822b1bd941a637086db1b59419e6df86429f67383c2fa860104de089402681cb10220792707c7c104de08940268e0e99f733cc67d8f7c9d033a047d950659b8e0bd2831c7ab0ee9418611382cc9bd737ac447505f9bd622327b1cf63146941767b18a36a0b73d8c51c5059951e2a4a82bca8f152941565478a90a0a72adc55d5051956e2af2827cab715713f5e7eb8acaa09b3f5c566504b9fae2b227eacfd5172d41267ea8b94a08f2f045e2504597822f0a7e9cfd317ed410e7e98bf89fa33f4460550419fa230327e7cfcf182940fe7e78c169f933f24623503d9f9231227d7cfaf18a140ee7d78c529f973f2c63150399f96319281bcf63147540d67b18a3ca0672a3c54b5031951e2a62817ca8f153540b655b8abea0572adc5605029956e2b0a813cfd7159d40967eb8ad0a0473f545cc50219faa2e6a80fcbc1178d40765e08bc8a0373f4c5fd50199fa2303a80bcfcf183140567b18a3ea0273f5c56950119f96319a6f8cdf1136d403e7e48c4aa01b3ebc62a500b9be226e26f7cdef13a5402628585011b59401e089811b1b55401611382d4a00733c467380be9d030dec74087caa0030cfc1a08daa9fff0fac1f487d09ffb3a0c7f64ffb9fee21147cf8ff29fd303fc08087c510863cbc3e287a51fd13fe61cd87ca9fef198413687c49feb103c20b87af011202e27f9c3970f953e163d88df508523e127f8cdff0aba048c0b54fef812a369a7e2c1171f893fb63e280ff05993fae2378ec49fd319b43574fe79a7e3b127f2c7b3097e10946fc4fe381ea3f8604580b89fbf3afc65e8e6c9ea70f143e68f531fb61e727eec46908de36a27edc5ab0f6d3f6626184bd1da9390e16887c49bdb079c0f787ce9c6303ec25487b09bf3148c3d94db58f6613f42944de3894a12a40e14dfb819e369a6eec5750f6d379e6f3892a9bdf37bc6f8cdf11bba37947008ddf193a37846fd8de31bd622344438db5131e25fc71f80ad121137766ee8de91b6a263c6fc892a9bbb36d44c88e4b131e37dc4b14de79bce34bc71f892c9bcf379c6f5888d1bc637ec6f08c9d1bbe3804697890e9bd737ac6ee8e2f109e2134718885f0fb621826dacdb51bda390449e893b1c86255440289569ec71ecc519853d14613f5e7eb87b91ec61eec56381a715893f5e7eb87cd158e169c5624f63958e3d8c5624fd7958e3d945624fd5972236fc5c94fd397e637145fa4fd198123e7c6034fcf982237246094fcb98be) (ReplayFast.packedGroup 6 0x468e2708daca34316ec83a519fa04a2dfa8cece9f1111466e3ab877aa333194c32c8fdca32f194c8b85001984e40046124f4d8f6236a47ee84411e9946563e681a50f71464e199832d1b55464605f87e90181463e6e78b04a31b11cc2358da8a317011c3e750a18f5e1ec422090a11a8a427a8c4ce571495461e20487d0a30b2be40e68afaa3071dec3ae8da91a72115c6a090dd01ea022c05f51819fba1ee40a88d471e6a11cc6d4517f8f6a05446a38e6d011612543d8517d811e1eba7d0c4d31f4145ee26984d71e3945e629f87b2a2ef1ec47b49098a2eb144c2888dac9e43089c1168f20a2e71ec42128445214545c63e28e8f219945be4f7900913d93ed65208fb5148545b66138e09184945965a08b3f22ca180c3e84e8f8ce63a3a8b5c7cd1b560d0c8b4cdbd1e3d459e68d8daa9fe3428c7f88df8a2b743cc6da915aa2cb2d043048b3ea2c735cc6d48d3d1a7e4322748cd411d21453e3dc908321b137863d986f30a0a43ba772c2f705fa36aa6efcbcb22ae2f32788c4291e21455e34191569f93309c3838c249bd740fc6f58e471ca226c47e48e4d13ba3bc472b8ddf1c9e26cc4e589e31be2392c4e889e5207a27fc7768e351dca27ec7e88a5514a237845368a6914ca3bbc818903320ae3bd47708eb520a6442c7738dcf1ba22c245828b0316422c7458c8b3716662cbc7eb8b4f1696453a8b0c1d31d95457e64987cea2bb175c2e687d0a2b714146d65159995e3dd28abc6811b5145565a08605167d45465918b1f221e45428a9cdad1b7a36aa8a8cb3716662d345a4914fa09a409c5c1914d9702444c8248be52029452e3e2822f1f21452613886630f95451e787914584621f0272fce5f16f9450e5968b46a2832cb45a1505595fe2c526e6caff16353b7e76f8dcca097412c6e6505794c2415a80ed01d20a944fe5309054a08341045234f639ec6291a6f0d0411499446e7b18a4c9f9f3f3c4f9501793b227ca778c9d913f138e64d689c29c9b26b44e4500fa01e3932722ce451c99404e8098e391de23b7e76f901fa03e407680e8ee59dca41068209019a0323f3e7e7903fa07e405c7e4cfc9201f379c8074deb9bd6446a82fd05f1bc1446682f91189bcb417c6f2513da0be446a809d05f202538e682f8e389de3417c7784edfa0be3b7a80fd05f203d407682f901c9dcb417c7725041a0be410280cd05f20313f3e82f8fcea07f417c81f5017a0be405a7e4d05f1f91403e82f900e9f33417c7cc4fafa0be3eba6f3d05f1bcd447682f911c9c7f417c71f513b8d161a2289cc68b0b9144de345847aa26b1c543065133836e0e22898c2c7058944be1a38238a25b0d1c0ee512b868e04b2894c34700b1449e1a38344a24b0d1c093512387060e02890c3bb0549447e1dd81589bd31d942aa4de59bca37a288dcde5128944766f2911c9c7f38fc88d51199c7e44627cccf9912813ebe7d789409bc337844a0511d9f32251a88dcfaf128d44666f089469bcf37846f35011a02231c288bd01118dd375e6178dd6a22b30b46eb5035985e40d272acc2d2069406e80d8c22a02b40546115021a0423952827d04f1ca9444e8108bd8a223413c5ec4e0796a6381a7ebcb531fad443e5a88fd6a21b2c9c59d510b964a2cea717cb271679372e6e58b0ea053372c5864ef59dea2c32817d02f20513bbe8178eee9dbb3b747774e3594b229c271bca5714e1327652c8a729c77295c5394e059406381281eca051c093bce5028ef29bdf37bc4f54e4b9bde27a2720ce411c9537a66f4903c9bbf390481e4f999f32249a6f0cde1124d3ebe6f08fae9c7b31cc63b4e3390be38ca700c8611c65403642f900ca0b721848065043a08630827e9cfd3183d408e811905a9cab408c5ed5049a0462f527eacfd5209141767ea8bd0a0b73f545eb5049a0922f4a81bd049179d37866f0890e9bcb37846f24f999bc23e62808cc5d202140e662d90389f9731647e54dd79872375a81acc371bad376e61a8dda9bb330cc6ec501b97d6406a80acbe9203540865c39020a09f2e148104e0796d2381a7ebcb671c0d39965b28e64a09b2d8c7324e6396c2398a813cb5f1cc539865ae8e60a04b2d6c7304e5f96b2397a809d013162d38e671c8b00a02738e457e4dcb95d2372a77acae71b9537565728dd49dcf2b8c6ea4dd395c2374a6e7cadf1ba5374656e8dd09de33bc46e74dcd95b2373a71cce391b993bc671c8adaa0532ad48144eef956640a2815cab120553b86557902aa05b2ab48164eb5955640b2828caa920a1414e55390509dbf3b7c829504b9546414a71cce3920953b7e71c8aa4a05f2a348174edd951640ba818ca89206141165439030a0672a148195047950640ca82bca8120ad416653f9056a03f407c82c505594f6416271cce3920a9407e53e8e399c72297a80eca631c7338e45224ee59c722922702ca1d1c093bce50f8e049cbb286c72e4eed9432397272dca171cb53f4650a8e5a9cb3284c72c4e5794223962820d0411cad3d8e5068e569c7338e47b15041941e38e671c89f0a03327d471cce3913ad3f3e4ed8e399c72270281fc9c51c7338e44d550179c7226ba729c98d1ca5393e4c58e529ca326247284fc99f92393a726c9851c9d38e671c8e4c9f9338e44c34e4b92ca392a81ec9631c9539264b08e489c8f257c724500fa01e391a722c95b1c8d))) (q (q (ReplayFast.packedGroup 6 0x45de22b8dfca40f40341f78e32a3eb47d43dd91bb240e45dc07a808b06e23b54736814b23d609ac13787c104c609cc12e920b243a364c8e7877919f247dc3db91e10f723da40a7920ea3c3482c0458df9197a36d43ab90690f9a456474f840f01821ebc65681211b4e47e476380eb1e5233f4680848b217642441bb822d1b560c747be4d938f66022c1b88ed5241639b407a876d1b261bc490f87b9034a3da40a787b70f9a48248fc80eb1bea01ac85387af23fa45648348d55213a3d546b791e0a43f022c76a920b1cda03d40c09083243e1edc2d18e8b1d8a488c9068e9f23f232b4060521f81ea37d40358ec10f5e1b6c8fe91590f6d48760a587c31e6633e63d991cf1bf23c4c7a18cf91f0947ae76a920b01ea02e47f98e9f1f3e48668ac87b6a417130c3d9521180d603aa8bbd1770ee9456641c84f6a3ab16dc83a52138f72387c85e8cbb027a39bc80451778f76481c8fa91bb1e661f0c8bb86f50f654836794880501d545de3d986f90de2052474d8cc902961dec8bb920d0f8945de3db87b3011603d414b822704d6401405f80b9196e3a7c64891770f9a06941e882af24263e548ea84c306de03ac8ac8e1ea2ef33b465b87b71d161ecc04580f51fb61d5c1ed87b922ee32b40a8817d242203ac27b91d51f3e335c1b451778f721ecc7368e1f06de0db426191771ed213dc85e80eb1f3e01ac9058f3aa41b1ecc37886f90f6e3a2c0a48e9b1992052c04580f5241a0974137827304c61f0490c8ed51cda474465e91eb0f9a3d940d287b92106488c74f840f01821ebc656812100d647e46d38ec71e5203ac4028cfd1a0243d485d850706ee43f46d551eb81161d543ab87b91ed2053c90491f901d637d403590a70f5e47f48f5521984de1f04131827304ba1ecc37886f90f6e3a2c74d808b01ea0db41c8838d24321f347b281a50f72487470f9083243e488c28d84bf21ea1ebc0359221241203ac24091f92122054c1168ef8a443201491052238f721ecc27b90690db613f476090f51bea12147a192219e5232bc8fc521f8f9a3a7c20780c11dee1ebc6568cc700d647e46d38ec701d633f485d521d8f723a2c3d9808b0986487427b90690db613f42a38ec121ea37d42428f431e5203248fc521d8f9a022c74f840f01821ebc08b806b1d8e0da485d822d219e0adc6d38ca9195603ac100908ea4331ecc04580f50eaa1d5c3dc81a31ed2482490c814f23f203ac6fa806b0f5e12fc8fe90a723d713dc8348d5523d63d5424490cca43348243dc87b31c3e42f42618cbb243213dc8348501214e37d4246848b01d6424486691f90bd619cc6dd921ba0ce36a290cd2091d3e103c06087af00d603ac8fc8dbb19560274847820103aa0da48c987cf0276429c246848b20ce45c2906c7b30de21be43db8e8b0296022c07a80b91d3e48347f991d1242b3e7c27b520d81ea022c05f80b919223a7c65987b70f661be437881491d3633240a5836f241a1f347b281a50f72484c261851b097e387c3d78cad210601ac87a921501d647e41bc8ced242f3cec1a790baa42b1f3406780cb1b4e1f3c1bc8ced066e42ea909c7b91eca3a2c3d984f71f3e3cec1e68369044a087c3e087cf23aa41a436d84fd0a8e3b0487a848501963d0a906c36d06de03d404580bf0172324474f8cb30f6e3a2c3d98fdb0eaa1d5c3dc81a5241a32b40a8817d029a484427b8f9f1e76400c8fc80eb23aa087c8c98368a4231edc73a84bf0e761ebc86b806b014e483e8fc80eaa41b1ee405c8e9f0f6e3a2c3d98e1f098613dc7cf8f3b20063da485e92092416009470780eb20d247e42808dbb214e3cbc246848b212245c42f59066a41732ec3d984c30f5e04942128129214e44cc8048dc71c4948267a187ef2131481e3dd80f52155481622b8da899f333e47d452039b4e48060a78e6ca3ff09bc3e051fd881e3a7c3e091fb84de02e28fcc28d053a369a8fbc75b0ea646528fac5750f6d462e028918a9e2f2d040fa8b3ea30f35dc6bc87b108da119c8638dad0972461c27b84091e2e36dc2bd90c907ea0fdc85151f39212115c48551e388e6478a8efc11d02321ebc21291df1e5947c62c390eea3df0a1c6d3518f9d6a463a8f6ca4f14d147ae3d78673235a3d541f691d71d1d47a66e88b02a3431f0c31091a0a3cf2994581905920a637428ced19d110d47963dd81472161465e3e291ad0896465a8f1cf5b08d637046d451c3823a04648e18df8a3c312242209170a3bf161c87851dd88ba36a28edc3051e0147663d78425235a43547aa8d451b52475e2e09066a3ab019403487cea3a72f2c33e8bcca3a312fc8be8fd8a39f37d46fc51cd8dea03fc83187c4a39734e486e51c9814e369a8e3c31d1b5547068e090a4a38b1ec46ff808f2146470e21287aea383147487551ab9d4a46ac6d651bf9d4a151c86c51bd9d1e3a9a8ddc7cb0aea1eda8dccf5b21f546de3dd80f51c3146d637886f91b5946ce7ed87cc9f6f11747db8da6a347138c8d151a5a27a391c72889b1234946c65a081f1167d46be2e19084a35b11042258da8a30f12e46a7850f0a1a461c27b51ab8f723f746d4855121e946a658f8b33169e41345c19113202a2f948248b81204e2d245a58b41167e2cbc0f88b191b4e2c4c0ec8b109d23360c74851a797962f3415482ad1b4d46964e38e4d137e39142b4890b20bd) (ReplayFast.packedGroup 6 0x3bd482291b123b9447e50389d5245e25548ce8de512fe393c80587b30de21be470989cf13ca1ec43dd91bb244243947ed922904d61f143db91f51c8e39444da89cb13c228047768a751c9640f437a8d4f215605140a48701183630c47998b570f86474c1398bab04de2ca45ee826304ba40ec56a8c69135215b48ac89b114ba3a7c2078413081615d44e38e350f5e315c4ee9255011e27f40608fd1196629545369045205e3bd46a091dd1cda3b546568117024245b48c787570302420c71090d91d8a447c75284fb0a0e06c46e38f1d035e36ac385861d0b9a19dc86583d903ea43f28c7cad50f761ee454f81a519363b8471e8a4f1dce445c5348b091caa411c886918f2225477681d8ad50f7631a4759836d23361ee454f81a519363b8471e8a4f1dce445c5348b09208e443475a8dcf160a444c72a8c2722d23092889cb23166e2d348268fd71706444c8a8901516062f946e8904920a62e0482c902714ca2d245258b331cae2c744fb8b13162217648b74d41a3623e1c66ac09d1b4d3a1637c91b51d0a13e43e85229a1ca46ec3d9922124521dd475987b724323264798c56d0f6932668be91d122b148667cf86e71fe548a691487b50ada1eda914d0e50f661bd46a791bb0f763ccc3e1922f24521ebc92a8f3f19661ec491090ab24322ca450389d512aa46746f2897f1c9e402c72586f10df2384c4e789e5207a05140a48701183630c45ab8ba91fb640ec56a8c6922fa023c05c80431f0e1edc53a91f51d16391c72889b51396278464c856d140226a48ac8a5d0ea23bb44d88f9f20d21b6c62b90e31c6a271c79d8dbd22de3acc1b7836d13ba0f54678916d13f6466c4fb8e3d1fa21ee454f8e57222e295464d8edd14a2292c72a8a6d14d22994822904720b23b8475a90531dce373c6e88dcb16162c1c8868b03247a089c1b48d1b232636ac3e78d2700c63df47988287004e494c6d3523d8f8a2f7491e4d4f96f63a0c5bc4c998f6e010c0478cb30f8612f42618e7523a2387c6e3873b1d660db47c0919b0eaa1ee40a6815102f605f46d590d708ae37f46f690fd06a6464c3e7806321fe007c87352298f661bc491087b1097e10948539229081e3f6c3d88c991f3e41a43738d4f1aa635548718f3b0f6e3e04740875521ae3354200909f21aa170479f8d4123b933566ff84410896477405f4c99a2b21eda90cc7b30dea05140a487c30e020bfc112836924321ebc0268f3f039602e40f28cb3010602446778c9919aa369c6f687cf00c6439a90cc7b30de2103c25f84252452429c8399219241f41a42f78d55213943968dd9221245e1ec43e0826f21ca1f343db920f1fca42f43d7520fa1521edc3e0826f0f663ccc37a87010f860bfc1128369079a15d479d50e5a3761f041379221245e1ec48728fe50f5e1edc85ed0730ada1ed2872d1bb21ca42a47ed87c104de1ecc910922f0f623ccc37a87010df21f0c11182ff24b60da43d783d9097e109491490a7217a438c79d8eb306de0db47c08e81233645a43aa87b921c2483c7c88e031f1a0a1c3418da7235a053c04290d51df23d6c909520f8f6219cc34d91ad214548de67180baa1cb46ec3e0826f0f66488491787b121ca3f943d790730f6a12f478987c324b71f0417f8e0ea1cb1f148e98bdd23761f041378ba916561eec3d99221245e1ec450389d512aa46746f2897f1c9e402c725903b15aa31a479986f50de21c0437c87c316ae30c485490ab1c26306c8c282ff044a33247ed8149139e383c5bc836913ca1ebc1ec903d097e109471e89a9214e26cc4e589e114023bb491490e50f6e29d48fa8e471ca226c44e389dd13fa3f4452a90bd18ae3cec87191171d023acc1b7836d1f02466c3aa87b9153e068c64d8a4f22d2309c8708e550ce646b492d8dad1b2e2c4c91b8c9d1dba29bc77a904522163b848878ee716122c8459b8b4d209a2e0c889901517ca41245c0902716922ccc58e8b051b9e3ad48238a69241e297291bcf87246e027483b525b8f661ebc21284bf1aaa13c484f5169a2d2382285ec5750f6d43963e0826f0f621edc2ba91591e76438c74f91fd1d660dbc05d90e51bfe02140b1919b196633c464c8cd521aa1ee46d387cf1d7a04ec85e51ef852247ba92ccb2f168948ce91987c4a4af2c4c4088b10a4ab2be40ea8afaa4a7021470f8cad017d49467ee90d4a49f44fc825517d9d3e103c8be80b8a49b29048418a42a4972cbc5c08b4b204d47a682991e8a3eb44f449e893b08e647d2924c93d08e224ea8c4d05313ee41648c48a64a48f07cc0f487cea48b3e7c3718ff2a48707b487e524197962f3491fc2b9056e369a8f0ced521c6482c8f0523da3a6454291dc5b920e948e622b90d6a3eb248c88c91f5121148de8d88f871b4e011c05280baa46b2d0440a8b3ea46719ec24f90d0a3eb248c88c913d121624ec75e9176a45f48bc8fa52318f76051c855522f8f7603d40a390aaa45b1ed408c8ed4a3431f0c21491a0a4572be42e18afaa2573894095912b07093e1e5a08b3f03ee07ac3e751fb80a647ea8fad1f51df21ed26cccd991f0d48a63da856d0f6d36666cc8ea6a44f1b5c36e8dac9c2726fc70989bca44b2c4c0eb8b109df315b43db52218f76052c85552239d161eda8fad1f5241f15b43db4d519aa236b28fac7bb01ea47d485451e19f3e456290ecb19165d)) (q (ReplayFast.packedGroup 6 0x1094796814b037a429c851844908961ed486587cd23c6438c2ba87b6a3c70dbc1b68f811d8e161c3dc91e3026e43ea865c44b088245c486590e3232e1d2c6c2877aa19711243da844b08823acc1b7836d1f02466c6c287b9232e478c79d90fb1a3604dc09e8daaa42f395462b91169e5749046a091509b970bec64cc3771e7543968488f5921c9460e13782ff0e3a3fcc914c74b212143966b68fdc9e030bfc7804f318f6e3cc43dd91bb0f66488487290a924521f340d287b9230648bc3d887790eb61dd47598fe50f5e307450389d512aa46746f2897f1c9e402c3db8fa3139e27948fa8e471ca226d44e589e114023bb4725903d153a29d40d5903b1f6242ac6648ad518d2493404791d114a626a47898df921e636d464e89b10f862d5c27d850720d23b744e3925513da32648ac89dd1dea27ec135825d04de09cc1318e9f081627dc7e887c517ba2ca45d580c11cae293c5258a6f0292353c76c8a6b208a3e448238ee11d6a3b9c6e78b09160a44346e587290e4229747368c5714ca32b488b90592482414c6e88b0322a239546188f2b0c4e41bc24f90cf1abe3c526e5c7b321e6141c8ad856d1b8e39b476a8cad022e04846d38dab1d8e07b418e90fca3071edc2b687b50f7646ec3d9922121ca42a491487cd0dea3b646a790ab02921c0460d8c311e662d5c3e186f90de2281c4ea922f12aa46746f2897f1c9e402c3db8fa3139e27943d891f51c8e39444da89cb13c228047768e4b207a069454e87b914ea06ac81d8fb119922b54634924d14a6327476e918304d60974137827304c62f745948bab1b9612f42618e750a36474425f8a5d134e1b6c4f78391072a1ebc53689b113f6315c92a808f208a271c7e891171dea3e4470f8ee113ba293c72a8ee714d22c24823910d1d6a373c582911317962f3492083d7057632b46588369018208b474f8043210a1f3c0ea806321b5372e1398bab04de2ca41358bdd04c6097454e8a0713aa25548ce8de512fe393c8058fa3139e27943d891f51c8e39444da89cb13c228047768e4b207a1ee49268a53193a3b7476c8d4f183630c47b287b318d226a42b689b114ba271c53689dd208a27f47708fd11dce293c6e58a69208e3ad46e78b0b221a485c7cf90690db61b9c27e85471d82315c87a8425222e11fc3d78e55238a424492a8f911d062c141b4911307ae2f2a90bca5d04e62eac1378b2904d62f743e2826304ba493476c8d4f183630c43d98a0718d2456474f840f0826102c2ba87af18ae49540479117160a3e440608e5522262f2c5e6924107ae0aec33a86790cfe19bc6dd8cad195602743e78da91cda36c40318eb307221f44847836909f6075411690a720ce121c8485183a3761eec3d9922121ca42a491487cd14ea069454e8a0713aa48bc4aa919d1bca25fc727900b0f6e3e8c4e789e50f6247d47238e51136a272c4f08a011dda392c81e87b9249a294c64e8edd0dea3b646a790ab02921bc437c8701183630c47998b570f8606ac81d8fb119922b546348ba922fa460c25e84c30a36474425f8a5d134e494c4f7836f0f5e29b44d8924113f64954839808f208a271c2ba8fd11dea2ca405c8ee113ba315c52780431dce445c5348f8716123954823910d1d6a373c582911317ba089c7ba82d5050e369c8019216a3071edc74581a50f723d943d991591f3e41a436d86e724323cec27e85471d823acc74083cd21ea435c1b4847f044e08b47ac91830f8a195c8485229a1ca46ec91787b1140e27544aa919d1bca25fc727900b1c9648a4135825d04de09cc1318b2921961edc7d191f5139e391c4f28e51207a26d44e589e114023bb479887bb0f8a1edc7d187b31c161ee40d192211a9e42ac0a2814914ea1de43a987751d662a7c7f287af183a474c5d58bdd140e275481d8ad518d2023c64d91d114a626a47898c9d13621f0c5ab8edd138e49547c889dd1dea27f47e88a4f14de411483f86e520d21b843738c311b7a15b462b8a5d1f1941fe56a8e0b153e3b847738b09221a1ee464d8a4f011e40ec3dd81a51c7a48843e28d4f0eea3acc60e91d317562f74634907f18623be46e287290aea29747e28e6d18ae29a48b6817b222e411c72a89ed1d6a27dc6e78e57160a292c8f3923c9df3023c6a787b918d23be452e8fc51daa15d40908c5722da463a83fc7c50c4e41fc83750cba1961ed42b687b6a197281c4ea922f12aa46746f2897f1c9e402c72587b30de21be470989cf13ca40f48dd8f3316ae1f0c914826b0f8a474c3d88273175609bc5948bdd04c609747ed90e524422b543db8a7523ea391c72889b5139627845008eed219626a42b6911f1362297483488310db61b9c4e38e351b7a45bc62b89dd13f627dc7e88e5714aa29445368a69208a411c817902b1dce372c85e808f23ba1d5c27e85471f0243640c08e6ca3bb023c3dd8f330f86495452e86f51a9e42ac0a281490e02306c6188b570df240ec63487b903463e448ee8f8da31e3b54090916c9f233e1c6a08043018142f63e287b30f5e10948538d55213e4274220844b0bd63a3c86750cb8dea353c37886f91c261c0460d8c3104d61f148e98273175609bc5948bdd04c609744ea8ad5097a130c28d91d1097e29744d389ef1d660e543d78e35136227ec8cd8c5724aa023c4e38fd10f722a7c70f89dd14aa053c76e8a6d1b4e) (ReplayFast.packedGroup 6 0x19ec336861d1e4a1ec456a8f7723261ee454f8c9b1d6a292c6e78a65160a416459190531c5e37445818d590f1216a43bd8f1522c6102c83484f69ab3148428e86f10df215b474587c50cf6187437a8d4f0e02306c61886fd16ae1f0c81d8c691ab21e1c3c58c271b6e352c71e8f151caa102c88b84f70dce315a6acc6730cda1dec7c08d7322c639b474791b50a9e34e439d90d6a3271d5c2d08f8121d216540a88e6ca3031eec3d887c50dea3c94858814b0c3a18a442190cd0cda19ec33987b714ea1bc437c856d14ba27544aa919d1bca2604727900b1c26273c4f28e4b140e40f44da89cb13c228047768e350dfa1f0c73c87af24aa474c5d58e830e022f7456a90a51fe23b4c8b8877b233636fc3c287870f121e2c3dc8a9f19363b745298ef514da41147708ee71612460428d8d211f3e41a436d86e706d236f42808e8521f636bc06a8f5b0f9e09748c9836d1fe5460664d903b1c7a309c52e86f10df23a2c50386f51a9e1c0460d8e1318621bf45ab87c318d227bc8538db713f6130c73a8d371fa2269c36d90c7149e26c46ee85e314d2271c62b8b29208e277488b910d1d6a39546e78b052225386e37c86f11c363c5426784dd2369352e3e28843175618746db8f151b5e102c7c384f7247a17c45945187a30e1ed42b687b6a30f48bc3dd8f31020203fc3e290cb0f6642448688d850cba46ec1398f59245242c40a591870f6e3e9c7408d4b1e5e36043378f81217e0d3c7f94d4b8de21be474585210a3a195c3d88d4b1eee35248c08e911a8a435c8648d589a971bc437c8e8b0a42147469c8d3d1a7e435c8648d4b1ab341a48da9159081617948638d5f1ab23c527d3ce71069e3cea8c3d22f0f763cc407f87c50f6604048dd909121a23d6486592291fd23fc429087b10a3a195c3dd90b102961be437887b71d16461c7bb91811d2235147d351878de21be47458d391a7a34fc7d3d0c920d246d48ac873b0bca435c3c890c6a45348a43da856d0f6d48a63dd81bd0dea353c3808c1b0df21bc47098c310dfa2d5c3e187b101fe1f145ee80fd01e6040481d8ad518d248a44218e830c3a18a47878bab219a0d947cf82fd05fe33345948fa70f9a3ec40d28f651db23b1c19d83d7066e1ee454e87b71b7a2f2c9248e8b236a3f6c8c3856d1b61461e79691871cf136c652e8f9f238a26048ce89d512aa248c3d79255022e269c70f8ed5198a331c1c989ed1dee380462b8e9f015a010c88b84f712121f3c72a85210a3636c450390a51b6e37ac6a48fba9fb71ec429a851f214642947f88eeb1e3a102c2eb90c3218e35c43a08da89f4f1bd43808f0f05fe2ca47418365199a0bf44218bab0c52187437c89d523a619b433d867322d2309c7d38fdb0ada1eda7edc6fd0f8639e43d792550df21bd43808e8306ca0bf48b48c271fb60bfc5948d17238a27544aa919d1bca2604727900b0de2384c4e789e51a9e306c6188b571c9640ec56a892318d229748f191d11daa39b44d481171366281c6d589cb207a34a469389e113da2cfc50089fb1dda3f4471a8a5514da41fc3dc8a9f1bba05f477787b714ea315c49d8ef5208a463c8d289dca0ff1d5c8cd818121063b4c28e90d8a3c7297437e87c324aa1be437a87011d060d9417e91691fb60bfc5948ccd1f3e27544aa919d1bca2604727900b0de2384c4e789e50f62392c81d8ad51d663e041c9919b0f0a315c3db8a750f722a7c8fa8e8b1936391c72889b5139627845008ef31c6e3b7477a8a071dda294c536904523c614742908db7232f45642058f14a3c7281c37886f91d16309c37a8d4f0e02306c7098c310dfa2d5c3e189d518d2429469084c30a36269c4f78db7136227ec69b89c71fa227748c74d218de21be47459159214e102c2f090c71d093e9e37e87c30f6239e43d79255175625548ce8de51302393c80586f90de2384c4e789e50dea353c3808c1b18622d5c725903b15aa31a428b8535106e147c50389ef1352428c8528ed3207a27fc4d98ec323363bb44e58a5d0f6e29d43dc8a9f13c238d48fa8c9b13f63b747238a531fa23bd47288a6d136241144e389dd1a6e463c2ba8c569a6f2d047c38d371f4d48a63d880ff0f8a040484890d11eb2195c91487cd034a3d943dc8fdd214a437428e90e921ea360469f8f2ea45303fc3e281010f62424432e827321a2471437c86f11ede3f6c9198fe91fe21474290851f245234842b687b69a433fe47408e6d0f6e3a2c8f0854f1d3e435c22b80bca4533f6c7c087850f0e1edc7458db71e2a102c22a84f721ae15348344ff1a14634ec8524e798f62109479690a31b0646b2836cdbb1e5d361685190a51a76360c79750cba45e1eec79880ff0f8a04048dd87b321961dd47598d8520d9383e7f287b0a0db1eec858814b0f621f0413782ff21c63f9483687af0f6a383c73c8ff09c231ec421284492145361607f87c1020206f43db8ed71b0a15b43da4d858f8209bc3ba8eb3248a14ec3db8779238a47448ac8e9f017a36143d782ff0f8a438c70892289b0b1edc3d884251e5a14b48518d850b0e11248d687b91cda11740d281a702a21f3439e8e0d9072435a76bc7c50eea3acc13782ff21c60e84836874b0f6a42448e282311dae38341b08363197a344c6909166a1971ec43e0826f01fe040437e86f50e021f0c17f925b044a1ebc1b08369097e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee46a49083084a10b43d787c302424394313862b1d8e38361b1836505ee471a872c7b70f8a1ec484890e504e6197479790dd1ff234e47408e0ca47b1eec08087b101fe1f1491491810eea3acc3da91c51cda3b5465e8a5d14ea1edc0de87791b0230745ee80fd01e640ec56a8c691ede474c705867b0ce61e143c387890f1637743dc8a9f1cf23b4c6138e3d18ae326c0d0817b02a2053c76e87af083e10b4210911714a627b40908fa10f862d5c53689f7140e435c92a90451cb6395c77a8ee1149e292c7738a6914ca2c2482390591d6a414c6e78dd1160a2c0c5918b1f1c5e2ce47eb91cb17564244313862b18623b5c5bc8e55165248f45a08b3f23623e1c0fa9177008636ac05e82632351472e07f87c50202195c7f48e91239546062b687b69a931edc9148d810f8a1ec485190a51da635cc6a490e51d2211b42c28d790ce218a47d090d6a4531f1486888432199461e8c387b50ada1eda8c3c7bb1e6203fc91787b10f8a0404865918710864334314861d0f661bd474191bb245242c40a58f250dfa1f0c37c87010de203f407991c523021f3490b8df5084a147429087b71d1615b489d87b91af634842418f1d0b3a36dc19d90bf06d2464c33a8f9f1cda3f748ac90830bda43643b69066a2771ebc3e687c31d0a44dc76a8e6d0242053c7638e71217e0da41bb8379056e0aec7cf838f1b56369c8ac81d11d3e439c84780bd03e6457a89bc7cd06da3b1c8c94e85829a38b26bdc4250f5e37d43e687b91af6348478a859f0cfe43d485f90831cda387c1b68d55822e3b1a690c7af081613dc7cf906906d236f42a390c91d8e0fc40e9812121b535ee3dc87cd0b3a36dc87a833b2106464c7364e2d822e387a90bd03b23023ec43e6922f0f621eec79880ff0f8a1ecc08091c52196461c42190cd175618a430e86f51d0627544aa919d1bca2604727900b0df21bc470989cf13ca392c8dd9229140e40f4858814b1e4a1bf45ab87c30e022f7407e80f315aa31a48528d490f6e47d4745856d1c8e297472889b5139627845008eed1c6a485c28d8e2d1af619d46bb8d79217e0cec690906910621b6c6aa90c11d0938b68528d351a92360c7f887cd0f6236a47698dbf0ef6161c3dc8e2d0ece44dc89d84790d0e0ae47ad52178ada29743e68ed9140e353c60d8e13186227544f790a713f6130c8e884bf1fa2269c70f836f06da1ebc52a89b124aa29b44e389dd13ee395c5288a69206240bc77a8a75208e40ac7738b0923263b1c0a68cc702a6055454e8ef72482290c75a804d0086373c5948f87160a15d48869113242d464e738838b06d1460691787b10f763cc407f87c50f6604048e290cb230e210c8668bab0c5218744ea8955233a37944c08e4f20161be43788e13139e279472591bb0dea48a4503903d2162052c7928d4f0e02306c61886fd16ae1f0c5ee80fd01e640ec56a8c6923a619ec3398e790f5e49543db91f51d1615b47238a5d1ca226d44e589e114023bb471a8a752302147420f852113de26a44fd89b11fa2271c52a89dd14da27dc8228e57205e294477a8a69208e40ac7738b09232635643ca85a10f2216a471e87b9153e309c78a8d371f76326c75a840b1642373c2ba84f71c5e2c148b14d59a3761eec9178f3101fe03cc07e90cb0f6648a48c387b10f8a040442190cd238a1bf43e186731cf21ebc92a87b70dea3c94858814b0c3a18a433d898112aa46748fa8e471ca24604503851d13de275437c86f11c2614844d489b1138e27744fb8e5715aa15b452e8de51c9e402c4e789e5136a272c4f08a011dda27ec7e88a5514da392c81e8e3514ea41148178ef514a229a4823902b1dce2c248c9841f1d16474c5d58d4f0e02306c6188b5717ba40ec6348d590f0e1d5c3c58c271b6e1ee454f8e3d1e2a34dc7dd8c9b1d6a102c5908dcf09ee38bc58286e722c717c462b8b29222e444c72a4d598f661bf43e1922f0f763cc408087b101fe1f148659187108643343398e790f5e495456a91bb01e603f491486f52162052c30e91c50cf61edc53a86f10df215b452e8a0713aa25548ce8de51302393c8058e13139e27948fa8e471ca226d44e589e114023bb48c0851d13de27ec7e88a5514da411429089a91362271c4ee89f71cae2944534904720563b9c5848e4b207a38d48178ef51d16474c5d58e831a9e1c0460d8c3116ae2f7481d8c691f023b54090811722da35643dc8a9f1936377475a8a4b18ae373c5328b0520b22c8c8298e2f1ba22c0c58f8b391fae458c20585f30bc23c545948b131b6e2ccc58c8793169e2cbc71e904d1696445c5c19027229a39526acd22f0f763cc408087b101fe1f143d990cb230e210c86686731cf21ebc8dd92292162052c37886f901e603f43db856d238a3e0476a8117024239b437e87c324aa1bd430e86290cda26044aa919d23ea391c7289181140e14744f789d51c2614844d489b1138e27744fb8e5715aa29746f28e4f2016273c4f289b5139627845008eed13f63f4452a8a6d1c9640f471a8a75208a40bc77a8a5114d2411c8158ee71612464c7458e830e023f7484185751b7e43640c1814f1ab2458e27b8f9f06d242b48b48ec71f3535662348e9f08163c746db878f22d2435c1b482f71b5643f40f68da71bfa097405e51938a42147453a87bb2162052c37886f90ada297474587c50ce6) (ReplayFast.packedGroup 6 0x3794727513da45644f2827cdb1209d40866d89020a037352c80d4e39a29a38e280acd4b2029410e6a590429fa7352c7e951119b624442824cdb1209141766d8905c9f9f48ac8a68fcea03b4534915901c9dbf48ac8a68edea08348ac8a69040a4ef45344d85275a29a26ca6f8cdf113a149ce6f889cea397472c3da4cc5998a36aa7c1cf83097a1ed2938ce8b0f6d49be14c8774a4db0dc474087431f2949ae23784690f823cbc3489089210a35dc934c5c11fb9499e13891069d773aec3e252658e4a0dc43e5516781ea4712692cd2522cd498e417917ca4c3420c0bf90ca9f731ebc10f820104063ee292fc7cb06de497617f8ff2a0ef15c43db5213829643ca759c7c10b763aca8eec7b11fba437284cc19b0116426285ec7c50c42434a88fc147044e37ba8f3c50309f61f4276bcdf508523b5c79451479f3e1c648a351af8f82103c8d750eb8f7243a441e90ea9b8b36dc78e50b78b7e42da77cc33105f20d9a7c6cb410c0e2cfa64fcc9f0f9d463e3dd80f52155453e8588e1f2366453a83fc5b720cd39068128e611be7478c8a04def86020d826fbc75d0ef1420e0a890830f71394e6f28e531c9e37dc7234e4b9be2392c4ea8def137a20344df4de5a45637944ab89551be639028f1cb55246a2d5a6d8cba91b621f045d591e322921f128f1cba922122eaa6d8cba91fee2eaa6a5cc1d1d36306a6f8cdf1229b269c90589a8a457222491587c1082e221a915c88900aa221a6f7c9cf1bdd390689e8e40a30b461491587c0a35746ac3dc52218a6e48828b1c26f1e7541863e2826b20c134de8fe84bf09ed35662078f9c9a43204c856500ba0161f0290fd02320362f945f38bdf23a6417290bd2170ae61eda7c1c4bf1f063f626c9caf9039e2bea922c1211d9548be6938daa9af734546d552178336485c6bd922f248a3f343b78f310ae21eda8f5c26f21c549163db87cb248a1ecc0cd83290df21bc40458147029615b42b88e6d1c3247ac139826f04c609ac12e87c11b26487c3bd87b9054205fc1e0522f8aea1eda6bdcd7b245d3a469058f391c3d48be3e5836b03363e047e6922f0ae21eda6bdcd7b06d63a426bdc72503361dec7e68579245d485e79987c2a1cb02e40608ce91a9332b46d34e918f9615d43db4fc39f861f326a1ca9f03122a7284fd09f1f3a350c6b78e8ea2ff405c7b151cb812e3b5288ec7c31b4e47e40f690969c7f38fc697911ca3d347a458c4ddd839642326c0d09d1a7a3e72805c7c504460a5c84a5061852e418289dc2ff045e0d827e2c3cd1e75451e8a38360a32f43a46a390d8a33b36f46d6523d9b7a3b1a8c3d0830a82387a865d09b0f7144ae3e5900304ba3cea84dcea521b1460e37c8ec1097646d2922d2452305488e37c86f1244549162b887b6a3ff1b948ff9244992f12fc3d74ed785421f0a8d9cf652365460e0cd90aa9d67103c8424fe99cfe1f028a3c7c5228e42428edc7b321e220dc87751818f8a187433b90cea377145c752850309f613dc26e87d09e631eec7988147237646043da51bba37648bc79891db0f663fa43dc87751d661eec855810101fe47148c192291dae39e43d7918124593b5e91487c50f7619cc3e681a51cd1460e08091c50eea3acc8c187af0ab648b28c1c7b10eea3acc08087c1238a384476a91c301fe04043ba8eb323063b5a7f4c7bb215604047f491810f693fa63bc87751d6647148ef855b1da9477e8ef87b0a3b73cc491787b10f7646ec0a387b324621bf437a8701020203fc3e190b10f8a476c18087c106ce48a47878ccd21223d64139865d1b0a39e48718f3b0a423acc1e68d1b0ef61f343aa87b71ede19ec7f48c970f6a3b0c2a1909a992f1ebc02586fd0f861ec48e28119017a3bdc70d8135192e33c4661912a9e633cc43da856d0f6d3cc68dd922f13aa3cc486591870f6648f43d887bb01fe1f143ba8eb30ef2040491480fd01e647148e8919d0f9a42c40a591cf1c1e3c943d78f1321e61f0c8cb87b90f6e15b47368ed51f8a053c0908ec71ce242fc1bb8379056e36ac6d3831d027a43f413181d11f4a15d487181fd06ba44ea8cbc7b121e636946fc87cd1d6636d42c384fb20d23ddc2af8e6d1daa32f40908ec7217e1edc33c867f232d46764ea922f12aa46746f287bb1e6204044c08e4f201646ec86591870f661ec407f87c50eea3acc8e889a9136627444f291c5247a48a43bc8d81183a392c5ee80fd01e640ec56a8c691ede474c705867b0ce61e143c387890f1637743dc8a9f1cf23b4c6138e3d18ae326c3d7841f085a108488b87c316ae49548e58627108618ac6188bab16f23c9472a90b1140e052c81e87b714ea3e8c8fa8fa11396391c4f08e510ada28044d88a5d1cda3bb44e38e3702a2053c52989dd1dba435c53689fd1dea41147e88ee1149e3b9c5348b09208e3ad46e78b05164638bc8bf8f771d2236fc3938d4904ba09bc6d38b292362444a6a4ca5d21c63fe48f082ff1d3e2ca405e911319e235028bfcd391ae645c28e5c10101fe1f14914867b1ede3acc8488fe923961edc7d090d70a8634fc8bf523d8f76040407f87b10f8a48a43bc8d810eea3acc4aa919d1bca2604727900b1c9606f48c087b70f6a29747d191f5238a47444e78e471cda3b544d489e51ca232f44d989b11396271c4f089dd140227f47798e5d1c6a48f43e681a51eca)) (q (ReplayFast.packedGroup 6 0x496481251278f622f743e2851d0a2e140c27d8eeb214a3fc450391591e5e119c889840b0826434c3e88679179544963db85730ada06943dc91b3037a06e49439263082e103c1c8826304ba1ebc0478e6d1daa03048418cad022e43646d38dab0a0e07b41d890fca4d31bd475b82ff165216bc56a86fd0f86495483087cd14ea069454e92bf0f7249343db856d14ba1bc437c8e1324e6335c3e2929b1bca49d44e589e7256627fc7798e371dba3bd418089d513c227ec72e8a5314da41147708ee7161244343e08d4f05fa2f742b989230ee631a43a78c571cce3ec488b8c311db239545ab834f07ae3b1c5e58dbd236a4ab45908b371fae3f6c85580f50f622554924914d13ba27dc72d8a4f14d2411c75a8dcf160a2c745998b4f209a4a945c0902716962cbc58c8b031ba2414c82c8a651496281c72b4fdba49a1f0c92a8b5703361ec44aa8a0724923f448a68a4f13ba29a44fb90471cae3ad45258dcf14ca2c1482c8b1d20a62ccc6e88b4f1606413458c924b2549335e83087cd0f6e15cc491856d14ba06943dc92b3257e493437886f91d162a7453a877318d23adc3a78c570dea399c7d8911718623b6472a81ab035216bc56a86fd0e021dc43b58e1324e61f0c92a8b57223e089c76d826b01fe27545bc897f13ca37944ff92751de6272c71b89e11dba27ec77a8e5d14a629b48228ee11dce2c2466b86a50d521a7c7e28f9f05fe0bf43e08b2924c6443484492871eba0d943d88955238a0cec7638a07249202fc05c8dbd1fa2453464891b5149e277495685cd14d227dc59090471cae2cdc75a8a4b1fae373c5328b0520b22c748298b331ba22d3c581904d16322e0c59791111696409c5c0904920362f9c82e8b7f204a2d147c38db300923f6c69b87aea50f46cc0a581b9241645627e2cfc506d1482e3dc920b097e4a1c3d7808f230d335e3db8e431c0602141eb80bf01720da41b28cad1d3e3e7c0a581b91d224562830c6f50dfa1f0c3d287c5044e3adc380911f257e1d3c37c826b01fe3fb47018287196e0f6c830836106d23cec8718145029206e468d8cd719d60db4954808524d21edc712856d0ae60e1492980bf017244948938ca9195602748b587cf1a16349c6948125004a43fa934d20b097a494c2b987b6a0c31bd437e87c30f4a1f141138eb704d603fc70183db196e3fb4143906125761c0488f91b3257e1bc437c8f9f05fe0bf417b87c124c61edc745856d0ae649a474e8ce3195232ac656809d01724b048ac8d3724161ebc70f80490372203c1b28cd7199a1f3c0d78063036a436c89381ff22d634a487f52c18de21be43d287c50dea1bf43e18eb704d6089c07f8e0320c20f6c3db8e8b05fe1f0417e8f9f0f6246cc380876b029614d429c851724420d9440791690f7243ac86c85470aca46d486f90c70d0a175c78e52699e7e3e743d787b9097e065c91091589f3b1ec405f8f3f1bfe02143d78da7097e10946e08f9d24d2435295fc7b50ada1eda95eca9f02f22a7295dc7c5044e0a447f6524583a64912765d20b097e3b2c0e987aea57316cc08090a8a56f089c3e24ff785fa0db48564e318f820c040a38e3101ea3fdc84490d3235e174473c8efd0f5e012c09a4ff78f620c0432b8ff70ca20f343db8e69032e1ee47ee90a50a3a43aa8d7d085235e07543d752b58ba243128b1c2ff22c54ace4f7850713d947a628d8e7513de4ab480b8b1d1ec62cd482b91e8a517391c4ee8e5124ee271a781c1971e0533de770902b153e411c92691eca54b2e0c810904925494ab69568b12a5333ad494c4f518de21be474587b69dfb1ebc77e804b011e3bdc6618ec706da3d4267fccff19ee3df26bcc14f1c3d360e6c18da91af235dc8634eb78f9615d43db4e439c861f149548eb72515390e72187c4a56332ac77b5237a46e02e28dfd1bf1b594abe70183d721654ab62ec8b10a557197407f87c49c870a1c1538e42a5531f146d38eb7052242528e5c7b50232472a928c7b1235a49428c2c0f5242d495692a91850f5d4a9e0438da6a54b2f9480a52a3832e1ee2950c4a52165468e4df91a3137946f63e6875723794a0686a8ec51bfe4a027fbcff70cba3cea94fc9ef13da4a76283813d0f714a6e4c08e3112fd4a666e78b05222537be0a38deea507188494152978602438a94acc311db23952949cb130baa2c426d8d0231b622f9472a90352086309c5f18781179a4172948d0b1100e42ca938c7790eea47dc3949270a51f1bf43e1528d8f8a0964945c2ab1c054a263e5825906f23cea943c7770a36436273dce7b1f094a16932836b0ee94a0e19287c2a503420c85a4df7832e37dc3dc527f9bfe482c2ae8ed4a4fb165c3db527b8b2e1eda93cc42d0f65393e19182fd06c138162ae8e1ea34b0d8c1b083231d8d47d674d8360a43f3bac3d891ad21453d067a0862d0f89352e3e282a71e8d36c66d88d4b243d48ae91591f4a2a3352c6d89150a22736c46a591129e57352c6d88f2aa35336c46a591a8a29b453491591a49bd745346d8922b1a9637aa811cdb120453f566d88fd4a06f36c481b5013a29a48ac809501fa29a48ac80f5019a456453480c503fa29a48ac81f4e4b9c96381281ece4b20793bce7258ef2a0bf48ac82f5119a45644627ccd22b1f313ebe9158fae9bcf48ac6f34e3fa45638fa726d14d1c99403e915900e9bcb) (ReplayFast.packedGroup 6 0x3b747768ef514a6442c53690451dc23b9c5848b21166e3f5c85080f5020237ac3d88f2d0afa109485350a1a5662c4c4918bcb16f21ebc2d78ad50f8625fc70c90a91c0637943d8816724ea10948c889cb13c227ec7ed8bdd05aa1a64354869f050e428490f8eeb1bfa43126f5c7b925662a7449187b7140e1ebc07f80f5020203cc8b38bdd0f6225544c08f2d24921094853921f0b06435c22e8909017a37ac8c5900d003638ca830ceb70e9e1bd437e86f10df21c043b587c3236641843e681a50f6e46fc93486db1f3e482a934d0610f9a3adc3a786f50dfa1c043e19269224a482e3e0822504de3f12892c7710ee61dac37a86fd0de21be43808eb7257e46cc83087cd034a1edc9349125241646fc66b87c51d161ee43e192870a3a13ec6d78ec5246203d40de81010f623c041b38f0f1fe2428c775833b1e5e434c6c18d611ae247647d990b90816104c2e68f1ca46346cc3b590610f9a06946d78ec5250e281c28b87710ee61bd437e87011d6e4afc3db857324d244949058cd70f8a4a6c3dc924d0ada29d4634874f18ae399c7d8911718623b6472a81ab035216bc56a87c3246242ac8ac814924c6105c207826f04c609743d78b29011e3e440608e5900d648348fc8cab195a3dac7dc8e1d06da35541b44daf8dfa1f0c92a85af15aa41843e681a5153a29d43db856d14ba4afc3dc924d25661bc437c8e1324e6335c3e2929b1bca49d44e589e713fe4a1c5038eed14a629b48228ee11dce2c247798e371dba3bd43b591b3237e4ab45908e2f0a2e147437a8d4f0ee21dcc3808eb70ae649a4892920b17ba248c634874f18ae399c7d8911718623b6472a81ab03522d5c2b18583121624f488c905f1c92394493b89c713c627ec7e88a4f14d2411c75a8dcf160a453c91890ab13aa45640a489dd24c6105c207826f04c609743d78b29011e3e440608e591b5e444a8a7c0f502024292943d269224a1bc437c876b236641843e681a50f6e46fc6e38cd70f8a15b495f85af0dea1bf43808eb70f864364841928701ea06f408091670f623c041b38f0f229e39b4195926b1af54a1e95f876b236641843e681a521b2420c87487710ee61bd437e87011d6e1edc2b99269224a482c66b87c525361ee4926856d14ea31a43a78c571cce3ec488b8c311db239540d581a90b5e2b543e19231215648840a49287214e281c9318417081e37d4137826304ba1ebc594808f1f22461c7368e591a2a045c9068ec723f23ee41b451bfa37e1ee26d7c7af00d62f2c92083d719520da47dc80ea9cb31bf43e19255153a15b452e87b925661bc437c8e131bca49d44e589d513c227ec7e88a4f14d2411c75a8dcf160a49cc4f389ff1de638dc76e8ef51dda294c53690451dc23b9c584910d1a9e2f743e2857312461dac5ab87b112aa49248a689dd22262f3434b86911cb144962d78ad50dfa1f0c92a90610f9a29d40d28a9d257e1ee492687b70ada297437886f91c2649cc66b87c52536379493a89cb13ce4acc4ff8ef31c6e3b7477a8bdd0ae6248c3b98c691d6e1d3c62b86f51cce3ec488b8c311db239540d581a90e022d5c0dc819b03763c041b083670f62255450387c1165208ac1eb83cd24923bb46a78bcb1e7642b48a68a5304c609741b6816713c629b476389fb208a36f47e88ee1236a293c77392ad14d22c248858b21208e2cdc75a8fd71b9e3f6c58289d5163a2ccc5a7904d254a2e048138b491f0e350402280c0a4d316bc56a86fd0f86495483087cd14ea069454e92bf0f7249343db856d14ba1bc437c8e1324e6335c3e2929b1bca49d44e589e7256627fc7798e371dba3bd45ee857312461dcc6348eb70e9e315c37a8e671f62445c6188ed91caa06ac0d491b30e021dc43b58b5706020bfc17e82f713aa1f0459489e11a9e27ec72e8a5314da41147708ee716124434934912506ca08b41158daf033606ec3d88955140e49247e8914d149e277453489f7208e395c75a8a4b1b9e299458290591646414c59b8dd11fae2c0c58f8b33169e41345c1912721b243a42a391b5255a3f6c58c8bcb179a2cbc33a82b90d2e2d2c73c8fdd238a409c3d78dbf17023e448108b45202a40945f28b7f2045449e5ab87c324aa16bc56a856d14ba49345038fd1149e29a48238eb51b9e2c145918b371fae27540cd89550f8a4a6c2b989230f6249248a689dd17ba4acc28d85171d4a45649569263081e3f6c131825d0f5e2f340478f910d2e449a6d7c6f50dfa1f0c38092691d6e1dc43b9876b257e41843e6830105fa0bdc17f87c1224a0d94115822d1652335c3e2929b0f6e06943dc924d0ada29d4634874f18ae399c7d8911718623b6472a81ab035246cc2d78ad52156482c07a810122ce1ec472c8b411e2e3e1c6d58daf24d6147428b8eeb214a3fc48ac8f2f08ce104c8698d5d23cd49ae3e087c50f72465c874914f08de045c79787af21a6103c9354e598dfa2d5c3e19255153a15b452e86f10df2384c9398de524ea272c4f387b9256627fc7798e371dba3bd44ea89e113f639745298a6d208a3b847738b09221a25542b989230f6249248a689dd13ee396c5278a69208e3ad46e78b0516462cdc7eb8d4f17ba2d348268b83224e43642b18547121646d482f92ad1c8a2c7471c8b33202e2d2472c902714962e04532902120b240548298be51ba2408c5818b7f1632))) (q (q (ReplayFast.packedGroup 6 0x3b9c584910d221e34cc82f8e451c72405c7b18f3520ae407c81690511b9e37445828b0316462c7c59b8b33169a2d24826902717062e04810901517ca408c5bf9025168a2cbc6e68a751dbd3cd63d78e01002e416a699c909013e242a8dcc6f50dfa1bc437c87010ee23adc83085af140e384c9398e6913aa279495c89811bca49d44e589e114023bb4954877318d21d3c62b8e67215203fc3e287a51f62445c94a8bdd01e64afc8db91c5216205240a58f2519322ca44aa87b124be353c56a876b0f8649545ab91b913de429c4fd8df5084210942418fd10f5e29548cf8d331f3e13c4272921920d23cec1b78dbd06f23b1c6d587b714ea0da478b856d0ae648ac10f822d14ba248c7238a6d1ca2411493b8cf7138e3b9c4ee8b0913ee395c79a8da720ce387c82080bd00861f3c00e80d1220541060569040a0cf36ec3d7908302c2053c65887b921b2385c86d859d1e5e0754833908b1ec236a279acdbd1d8e0da41168dab0f8a370c79a83b1210642fc86482b71a8a4072699c7010dea1bf43e18eb7257e16bc83091b70f621bc437c87712162052c8dc90a7084a1ebc8cf8a071c2649cc73489d513ca4ae44c08de524ea272c4f08a011dda27bc4fd8fd114aa120c69984211bea4aa43b98c690e9e315c73390a901fe1f143d28fb1222e4a545ee80f3238a05247928c9912aa497c6a78ad524aa2d5c8f4882f082e102c49180bd1ea21edc53a856d245629747238a6d1ca2411493b8cf7138e3b9c4ee8b0913ee395c87b90e306de35048208da71e6a058477b8c93198e37b47638dab06d20ec410f8c9f21f93cd675e8dc30f8a387c08b8ec71b560da41d8822d217e3cd415b8469203b3cbc86950419bca49d44e589e113f63f445288a69208e495493989e514023bb452a8a6d207a3274822902f1dea44343d78dbb195a32ac04f8ca914823804847890b1276292c820901d03aa299482b9051205a374c6e88b05160645445e58bcd0d1a19bc33a921aa1ef15b43a787c50f4a3d4438086fd0f861ebc8cf8c9906b20d3c87b838b1cda3b5465681171b5633ec6d381d121ce457e84781f303d2457a67dccfb076242fa87bc6f5069e0d642b6874f0f8a1e947a887010dfa1f0c8cf877318d2315c7338fb1222e4a5464c87b11ff23e9c87b836f19f635046d38cad013a32ac6548a411c3e045c6d58d2b076634b43dc8e5921fe119c2ce87cf1b721f428dcd0610b5e3adc37890a901fe03cc95f91b7257247144c08a07216205240a58f251cd21ec4954925f15aa1d3c28e91b921463fc48f4855908be105c20780bd0f5e1d3c3e287a51ea21c0437e87c3233e275464c89550f621bc437c8e130f6e36c4915928a9a6f394493b4f5186f233b479d834f21ed326617b8c98a33f0bf41b692449b631bf43e1925514ba1bc437c8e1324e627544f28de524ea272c4f08a011dda27f47e88a5514da40f471a8a75208a40bc77a8cf71dce2c2488687b70dea1dcc634874f18ae399c3e287a51f62445c94a8bdd0f62353c5ab8db11b7e0dbc8718e6d1daa0d3c8418117148636ac5278f17253e29a44fb90471cae292c5329059205a373c582919f0f722a7c1d9813d222642fc87d8bcd08e63aa28cfca75233e1eda6d8c7b10dfa1f0c6a08db1249a467e2c4857d1cb136c63dc8e851eb636ac1d9813d21f546e67cf921920d23cec1b6836f1b7a13f4280837706f236ac3dc83b3237147a68ac87b6a5531bd492f8d4f20c24afc75b874f18ae16bc56a86fd0de21be43808e670ee631a43b58b570f8630c43e68e3d0f4a445c3e2911f044e09ac07f8fed257642cc70c90a9050e052c0a28149032e281c9548b2923d215cc3db51e9a4aa2a743dc924d1c2649cc4ea89e5256627fc7768a5312fe379493a89cb13c227ec7e88a4f14de25543d89249227a391c7289277138e27744fb8e57149629ac8188ee11dce2c2481e8c9d1dde3bd48868e0324c62f7c4918f9d196a33b474e809f0f6e29d46a0890b0ada16848df9047221e417c52e86db255a3ad47228a6522b22c846e78e3920b22cdc5829053169a47a46e8904d16922c0c5c1902716322e0459790211b622d148cf52a9a0c216bc95f86f51d6e1bf437887010f8a03fc70c87b12166052c3e1826b24be498c854911f0e9e0bfc871816725523d4483987af097e109469b920f214d4aa62b987b6a4bf3adc37e87c30f82496c112826f0f5e497c3e687a50f8a3fb414b92a908c645ca954c6f50e021bf43e18eb70f823c040a5925b0f5e12fc92f87cd0f4a1f14112826f1fda0a5c3d88425214e03fc14386f90e9e458c7018ceb25524afc83085af2152065c3dc82ff21c60da41b691691d021dac7a890790f6e168486f90d70d021a0c2c191ad21a9497e75b92bf0dea1f0417f86fd0de21be4380874f04de438c1b687c3044a37bc4ea925b0f5e12fc8b18e811e0205140a5836916f2497c595906118ae16bc56a8e670ee631a4709925516ae0f3c1bc83c307960cdc7638fb10f6e2f2c6de91171d1615b42b991b5252a29748b38deb2152059c69b91fd1b2e42826f5c7b90f5e03d408087b11e5a1094853921f0afa160c6f590d71afa2c4a8b3c1971e0605348db92b922ce387c3d88f2d19763d6c0ca50a196262f2c53a87b724e62794503903d16f21ebc2d78ad50f8649545ab87b9153a49349598e3713fe) (ReplayFast.packedGroup 6 0x399c61887b714ea4aec3e28bdd0f4a127c34b8fb1179a445c94a91131fb62d045898b11255a356c2ed8e75237e3b042ce8f14a577353c92a924d256649cc3d89249227a394c93a89cb13ce27fc7768a5313c227ec7e88a4f14de29a48188ee11dce2c244aa8e47020225fc7289277138e27744fb8e57149629948198eb51b9e2c145918b3720b2414c6e88b03163e2ccc5a7904d1706392c64e8eef1dea44344918ed9044e3b6c3548bdf1c864aec7018d331f3a0ac482f809d1f0e39148898b491c7239548139017222e2e047b19105209244fc6358be5209640e46e68ddb165e30ac5a29043204a2f8c5bf905ca29b1bd437e86f10df21c0475b874f257e4aa473491b914ba065c3dc924d140e2a7459485af20c246dc76c925f18ae2b5473387c3238a453488f82271db603fc859926302961edc53a8e8b0ae6248c05f911109ee3e7c90c906906d20db491e51118dfa2d5c3e1925525661bc437c8e1324e61ec4924913d1ca649d44e589e713fe3bb47258a53193a27844fd8fd1149e29bc7778ef512aa391c4c08e5124ee271c4ee89f71cae292c53590311dc23b9c584910d14ca40cc75a8dcf160a2c8c59b8fd70dea353c82c90531ba22c0c58f8b33169e41345c191110ee631a461885211cea4294956846f163245dc597890b1696417c8138e45170238e482490171ec644fc8259055228640945bf905d17ce406c72a9117220a3ec463587a520722f7c7cbcddb1ea32f8c833d043185545367348b290f8a2f748a685730f6d453637a92a90ee631a475b874f18ae399c3d28fb1222e4a5437e8b570b5e2b543e19255257e065c54e8a070f724acc37886f91c2649cc83091b70f62492489e8e5324ea272c4f389ff1dda392c9268a53193a27844fd8fd1149e29bc7778ef512aa391c4c08e5124ee271c4ee89f71cae292c53590311dc23b9c584910d2372297453290331d6a373c5828b23166e3f5c64c925f1a9e1dac491914d1b7e0dbc87187b714ea0bf48338fdb22a6444a833c7b90f622f2c5e686750cde3f746d485492381453649186f525521dcc6348eb70e9e315c73387a51f62445c94a85af15aa1bf43e19255257e065c54e8a070f724acc37886f91c2649cc83091b70f62492489e8e5324ea272c4f389ff1dda392c9268a53193a27844fd8fd1149e29bc7778ef512aa391c4c08e5124ee271c4ee89f71cae292c53590311dc23b9c584910d2372297464c925f1a9e2d5c53a87b7229a34cc7bb514d96ae1f0c92a8197153a1ee49268a071fa2293c95989f71cae292c53590471d6a373c5828b23166e3f5c6d3924106f23f6c8898f3d22a74ab478b9152a37315b43db4f77a4e644f472992751396279c4ff8eed14a627844fd8fd1149e29bc4aa8e471302394493b89c713ba27dc72b8a4b14d640c47708ee71612417c7228e39202e3d8c53390331d6a373c5828b23166e415c8298dd116062c7c5998b4f209a2e0c7258c9d1dde3bd48868fd7227e412c6e68b2f1696409c5c092a520422f2c5e690150cea2f9473c90231e6a2dfc8099143204939a637a8eb70dfa1bc437c874f2552326459485af257e41848db89550f62497c6a78c5715aa399c3b98c691c2649cc3e1925516ae39a48588f25257242a44ea8149140e26048e280ff01e6279481e8de50f8a2f7493a87a513963ec44f0911714024a547768f77237212f425f85210a3639d48e88e9114ba1ebc85189ef255a0db41b790831c6a117c4fd8a4312463f445298a4f14da29a4818902f1dea442c8a690671b4e0de47a88fa7121202f488c80431c8e3e1c728910f24ee271c4ee89f71cae292c532903320563b9c5848b21166e2d348268f9716662c745828dcf1d6a2a7c0c38a9ca0cf420c521925502a632bc6d5893b1e2e419a7cbd2411b4e4a947a88b81017a409c0218f87169145368418a43149e29a492a8ce123623af4920910f12761edc53a914d208e33dc4ee8ee713ee2c2472b8b2114962cdc5328b4d20b2413481692a51b9e3e5a7bbc6f50dfa1bc437c87011d6e41842d78a071c2649cc73489d513ca4ae44c08de524ea272c4f08a011dda4aa43b98c690e9e315c73390a901fe1f143d28fb1222e4a545ee903d01e64afc8db91c5216205240a58f25193225543d8925f1a9e2b543b587c324aa2d5c49e8f77229e3cb489e855908be37d428e87af1c8e297449189ef233e394471a89fb24ee3f444e38a5513ba29b44fb8e5714a229a4818902f1dea41046e18cdb19ba33848af8a411c3e292c08b8a651d8e36ac8198cfb03da0ec4815822d217e3b9c3db8a7519e60adc58490591e8a434c886902d004e00847978dcf017a38048f98b051e56407c58190511ba1457e6708cdb248246c452e8a5114d23cb43d7919f1a9e49548418a43238229d45258e85076a411c67b8a651d8e36ac773905903da2c2481690fd221a373c0c18b05153e444a820c7c31e5a1ebc8cf8923238a26044ea8c9912aa353c5ab9041210647043db8e85029e3b1c6d583b31ce20de46d3836f03a2438c8f08359082e439c8af80bca08327bc3d7893d193249545208e6d1c3e0dbc08b8dab1e2e419c6d387b706f243ac1d98fa6a0cf297493989e51bca49d44e589e114023bb44fd8fd114aa29b481e8e35227a391c7289277138e27744fb8e5714a229a4818902f1dea292c53290332056)) (q (ReplayFast.packedGroup 6 0x2c248868a69208e02143d88d4f1482292c5329059205a373c5828b23166e3f5c65f915322fe37445818cb9163e3b1c7568fc316662d3c8268e6f202e3d8c89f924b153a4af46a18f0307663c9473680fd01e602bc6d58e910722440c832924d192a334c21287cf00221eba925cf770d2e2f3482592a51b9a492a737d16f253e39ba65cc6fd0f8649542d78ad51d6e1bd437886f920c24afc734826b0f8a281c70991b712aa4a6c12e82631936369c699905f1c8a38e453a87b70ada297452091191c8e394493b89c713ba3bc472b8a4b14ca41648bf8dd116062d5c59492731bca49d44e589e713c2280477689fd1fa229545288a6f207a3274822902f1dea33dc7738b09221a29a4823902d1b9e2c145918b371fae0214954877318d21d3c62b8e670f4a3ec488b929517ba497c6a78dbd236a4ab458e8b33169e41345c18b19165e2d2c8138b8120424a9480a8bcb179a2f9434b8675204639e45bf87af1e6a409408b90192286387c7b19055032e44fc54e904aa2ff414c8288a9f227e4acc8bf515396ae16bc56a87c324aa49cc13587c52536379493a89cb13ce27845008eed12aa34cc88c8e471ca249dc4e389dd13fa3f4452a905f1c8a38e47788e5714a229bc81e8c9d208a40bc77a8a5d19ee3b9c584910d14d2411c5208a4b14ca41648168dcf160a2c8c59b8fd717ba0e341bb8f6b032e1ee454e92b31eee414c34b8dd1179a2c0c8a891531fb532fe37e87c324aa16bc56a86f10df21bd45ab8eb70ee24afc830925f25522ca4734826304d61f145ee87a50ee631a43a78c571cce3ec488b9295193609746d38a75140e384c94d8de524ea272c4f091b712aa34cc88c8e471ca249dc4e389dd13fa3f4482f8e451c723bc472b8a510f6e15b452e8a69208e29045258a6520b240b46e78b0524e6279c5008eed14aa29bc81e8c9d208a40bc77a8cf71dce2c24886808524ce353c65f90171ec644fc8288dd1160632e468f838d06ee3dac6d581971e2e476268fd25515aa384c94d89551a6644647238e5124ee271c4ee905f1c8a38e47788e571482292c5329059197e405c7b1913f20a237445818de524ea272c4f089fd1fa229445349047205a373c582927313ce28047768a5514de40f464e9045205e3bd48868d4f1d5a3f0c68f8cb5015e42cc854814502924af46a08f771c6a454265cc6fd16ae2ca42d78ad50f86495475b86f50de21be483092bf1cd209ac3e28a071c2649cc94d8de524ea272c4f389e114023bb48db895504ba098c64d8da71a6644647238e5124ee271c4ee89fd1fa2295482f8e451c723bc472b8a5114de40f464e8a75208a40bc77a87b70ada297467b8ee71612443453490471482292c5329059205a373c5828b23166e3f5c04292a90ee631a43a78c571cce1e947d89117252a2f7492f8d4f1b7a32e48da8e1f255a065c3dc8a9d1eee3f6c71ac6971799347e5918b37163e2ccc5a7904d197e3f5c5208d4f1c2649547568fc31a3e36ac78b83b323b3454454e8bcd0d2e3dda68fca411d161ec47098dc71a3e36b473a8b1116322cbc5a5902717024a945e686970cde19d47bb91d9153e350c75285472206005c8644c9b9d6e1bd437e86f10df2418495f8e6904d61f14954877318d21d3c62b8e670f4a3ec488b9295165216bc92f87c324aa2d5c8d88c9b14ba38d275ec93d1d7a24ea65fc9ed22de4a7c65f8e6e9c6b281c3db8573124638d2926ca9f153a065c78190b1229e052c2c490a6993715b43db4e3584c633849208e1324e609ac3e2929b1bca49d44e589e713c22804776903d17ba46dc4aa87b11a9e2b5471a8c9b153e2a7492692b324923c0c52989fb227a02bc5368fd11c8e24245278e5120be29a493b8e452062271c71c902f13ba3bc480b8ef51cae3d8c88d8a6720ae40cc816902b1baa373c5848b05221a45445818dd120a229d489f4c9b9c2649cc13587c52536379493a89cb13ce27845008eed207a38d41318ce124822f748db89550f62353c56a8a751dba3bd464d87b9249a4acc9248a5313f644f45368fd11c8e41145278e511dc229a493b8ee7138e2c244ee910d2531326e56a92731bca49d44e589e713c22804776903d1c6a3b7477a8c9b1e06294c0578a6d1212411488c8ee11c8e3b9c7288b0924ee44344e389dd13fa4a647e891ec9cd32ca437a85af257e41848db89550f624aa492f8d4f1d6e1d3c62b8ad50dfa1bc437c87011cce1dcc634876b1c2649cc3e1925516ae39a40cb87b9153a281c92692b32492392c89e8e531c8e49d44e589e713fe3bb45298c9d237229745368eef1dea38c44ea89e1229a27ec66d8ce123623f449208a4f14d240c47708ee71612443495d87c517ba4a6c3d28e511f6249dc88b89c7252a277453a9299a08e4a6295dc0ff233b0a1c15390049c63051c180911f1bde13d4279929706ce42cc3e2822d06da05947638e312339453637a86fd0de21be475b874f257e4aa473491b914ba2ca42d79061236e497c62b877318d21dac8a681012166052c0a2814916ae16bc56a87c324aa065c54e8a070f724acc70992730f62492489e8e5324ea272c4f389ff1dda392c9268a53193a27844fd8fd1149e29bc7778ef514d240c47708ee7161244344aa8e47020225fc7289277138e27744fb8e57149629948198eb51b9e2c145918b371fae118c49192631a9e) (ReplayFast.packedGroup 6 0x1f348d981971ef642a2795cf2b0f6d351635391c50f653cae2ba87ca9e8b3a047cf874521593c9679287b29b431dd46d0877a99f747447894e899bea10947448f28a45b1ed4047922ca2bf2c648138b35169141067cf874921c546263dc8a9d2566462291ed1450f6144463e68d0b07463f0a7cec26720e549e693c87c29b4737e46d190a69df30f2c1b44cfd99fa33b477c4f0fa5063c3a6adc2ab1e8d481679284bd1c3d35f66be92050f6d33de67b87c0a5770984849514d8b0e476a718c7b3097e3c428a2c42d21453a0e7419144a3733b1c7e18ceb217d394e1e88cb71c4a06bc891d123036546968d28ec710320d9a725c0f905a9422e8458831217147b60a68176a23703d48554e358f8a1eac7bfcf7f0f89476659592571651329692e87c0a1971ee46c6875b2195347e6cd90b89fd71ee43ae8feaa3d33a7c8f48d1f194a02e2953c099254d39ee3d98e7b1bf1347e74f91e9017233c47f74c9586f23fe2832d00304ba3fe276bc4251dad375e75290f099d303046748ef89fa73f4c61451139f7a444a707d1791c1d4a0694087b4a377146c8dd5147a28e4242821d0431bad40d682190349be337c44f352759be227926f2cde524e9440e484890b22ee1eda792c4c90f5e048c26287b49a8703dc3d884a702021eea7dcc22b1f71460e8c187b29cd706747354e0d9c9e383276bced70f61494e92987b4a2b7456c3d94e7d9cfa1ed27fbcff70f953c0e78187ba9bef06746fb518f833e463a742ce850f6945f620a917ca38b022c8e251fd881a47f26e5cdcb0f954af621287b29e233c443d9519f8646467a948d2910f75473e8bc91cea41348243d85207a40e1eba925c3ab07813ab63ab8ec49d972cbc5988ecb165532e65a08b3f16262c4430285d51b514a662b687b69fb72c7458c8b33165e2d3c6a74ea98cde3aa27ded2551f7a1f0a8bcd17902961eea758c7b10942428a932d2651d613dde13587cb0aea1eda65fc4b7236939ae0cb919b0f713d963e68f651cd549365209083148533a605c8ce901813b2e594925720a9353e5a58e651ca2353a67bd0c3108242226a7d2951a9e2e049524fe79a763f9a6fdc0c91bf5327675290e921ea1d6c2a38daca4ef39949528b811ca3409c73191e31689326e09b8e6ea5370ab415491571b76369a77ec7b90eae436284dc7b90eae426a933c7cb24ce438a869c7cb04d6438a750c7c30b763a8294bd2970f953be66548da6a2c7458c3e552739b3636747c94fb3829616c4855525d8f9609bc92e4d31a10a34c485c51e99d3e02ea673d0e319ce42b2734d061242d4aa6655908ea1331ec407a9098a4bf089417f8368a043443c5a6904d17062d248138b8120422d148128b7f2046406c5f28eb797ce2f7476d905ca57f0dbc12f82911f4b07447d25061a0c24afc75b874f0dea1bf437886f90e021f0c92f92a91cd2089417f8f0122c609bc6f7836921c6052c74083cf07860cec3db91371d1636f48da9069218e17a42f385df0bc647a47d98c969cd31bd42d792bf20c246dc954925f0dfa1c0475b87c31cd2499c13587c524e627540a3830109ea13cc85983671e1e3be48d79089020202d419590d31aee401c73c8efd026949ce2d792bf20c246dc3d88eb71cd2098c12e8f5b24e6248c2b987b69eb724f449d92491eb61ee2939ceb70dea1bf437886f90e02418495f8e6904d61f145038e1324e64a6c6f292751396279c4f08a011dda40f42d791b712aa09741318c9b1b4e34cc88c8e471ca249dc4e389dd13fa3f4452a8c9d25521dcc634874f18ae399c3d28fb1222e4a545ee8b290f62497c6a78ad50f8649545ab905f1c8a38e47788e5714a229bc67b82fd06da3b2c8cf87af084a1edc53a924d0ada41147778ee114ba3bd47738a691612411c8868eb51b9e2c145918b371fae32fc5208f6b032e1ee49598f7702023f6a65fc6fd16ae2ca42d78ad50f86495475b86f50de21be43809061257e39a413587c5140e384c939929b1bca49d44e589e713c2280477691b712aa09741318c9b1b4e34cc88c8e471ca249dc4e389dd13fa3f4452a905f1c8a38e47788e5714a229bc81e8c9d255233dc17e836d1d961ec48cf87af084a49347778ef50e9e29d48228ee11dce2c2488687b70ada297453490471d6a373c5828b23166e3f5c3b98c6918ae399c3d28fb1222e4a545ee925f1a9e420c0a78a430f724acc7bb81011e1a3f6e34b90b3179a052c7ed92ad230533de75b86f50dfa1bc437c9061257e39a413587c5140e384c939929b1bca49d44e589e713c2280477685af236e255412e82631936369c69991191c8e394493b89c713ba27f47e88a5520be391471c8ef11cae2944537903d193a4aa43b98c690e9e315c73387a51f62445c94a8bdd16521ec492f8d4f15aa1f0c92a8b570f6e29d42b6904514ba40bc5348cf71dea3b9c584910d197e420c0a9814f148639bc54e8f771e1a1a5c0af8bcd25323c5c8a9cdab05ee0ddc8564cbf965216bc56a86fd0f86495475b86f50de21be483092bf1cd209ac3e28a071c2649cc94d8de524ea272c4f389e114023bb48db895504ba098c64d8da71a6644647238e5124ee271c4ee89fd1fa2295482f8e451c723bc472b8a5114de40f464e8b5724be4aa45ee87a50ee631a43a78c571cce3ec488b929514ea41148178ef50f6e15b452e8cf71dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42be1bb90aea1ef3f0c1bb8daa9c6f37447c050219f024a9269bd0171ec53b2e6e68b351f7a2d247288b451d4e409482490f917ca41745f19189a0863b648334fb59f6a46227decfbd1d95364e6c98d369ef73dec810517f9f6a45fa889cfb51ef6444a8d4cf7b2351404e7da8d931f7a404a80fcfb51b26407a80ccd93203140fe6c9903e9cbf3dec72f500f9b26403a722cd931c8940a67de9028a0ab3ef482a504f9ef6413a6e6cfbd1b993f3e6c98fce9dbf3ed46c98ede9deb3ef477a4f639f6a3d8a81ed03d1f6a38da71dcfb5207a38ea64fcfb514953e067de8b02a1f33dec5bf4df19be227fa6f2cde51399462e6f88a009b8b3ed452752b59f6a294a686cfbd1609464e7de8b089d4f3dec5c04ef39ef62e0a8afcde51395431658985dd162135465998b19169e3542690cd211ff1365e6cb90c49fdf02147f75151898e12ec6d652a59ef62c8c58f8b39169a413470392a522a22e048ec915ea2772c646a8cb2f24ef3dec93b4d9f9b3e3542720d1431c8149de5a59276a4e31ecc8ad875b1ce941e63d8842d21a945ee37a87ab0ef13e3e3d98ec1106643ca92ac82107cd493675285d723cd3cae2d68f2aa07b37c4503903c9be31edc6f28df11f46272a7dacfb5249a1ed27decfbd0f8249547c787c29bcb37946c9c9811a8625fa7c7cf8f1b261eba93acb3316322d3c5978e071a9d383694a91169d5b1ee42d08eac9d1b1bc47a4c75b0ef13e2674182270f8610b47c44ded8f7215047ee8ec49f8f380400c905aa0ff2f2c7548bcca4af2c8c59b8b391652495c58e4f5f9ebe41fc6d44f51a09241745f28f50a32b1d743aa91949e530c6c1908daa99f710942638df8a28b45143d84f399a16341c71e911722da39527a0c7270ee93dee5bd8e8316f140ee81d87b50ada1eda795d1b3216549b629d8df8a07740ec3e585750f6d40ee07f903b24da189c31187c10f863cac14b87b10f6e1ecc29d8fe50f5e15cc7ce4f2b81fe3cac7bd826b24da3d04352903b1e72189c3e082d519f6066c3d88f29216645e43db8fe50ae63e743d74f2981fe3cac7bd826b24da3d0481d86a51e720b5467d819d0eea0f443a68f9499f703fc85483d10f6e15d47ca4f7b8ae21eda6a2c287054e0b52936c7b301fe49b46a290ab0ae21eda6a2d03b1a8a1a9407f9179028e3dec0df87b71e7247448e78cfb0f623ca414c8fc71f9a37b47984cfb9fca33ec3d74f39a4ca0dac3ba4cfb84d603fc8e88cfb0f86496c90c917d22b13dee07f90a90ae21eda936d03b0d4a06740cd81970ef21dd43d887b91f9a382c936917903723f943d787b724ca09ac7958d4501fe3dec3e0857524b93dee0a3917924ca4104310917d0f86156c8ac92bf1e4a42d42ba857321c602fc1a78cad1eea42fa936c6a5033a40ec0cb87b903361dd4936926504d61de47418f2b1a8a1a9c07f8f7b0f6e3ce485991b303523d2474683630f820bdc31086290c3a1f0c70692751ff20de472982d505220a1c6d3815322f615b42b990b520f2045c86b87af0b0a3cb28bdc19d0eea49940cb87b903361ec48bd92711e5a42d408b87aea4eb15d43db4f4986920f341d04f398ae21eda7bdce8306ca1edc07f8f7b0ae242ca7bdd03b0d4a06743ba92651e560f342ba8f94a07709ac7958d45249a1a9481d86950d3a1a9c07f897f1bca3a6c90b87b112aa3dec932836b18d23ce47a48e8313aa2de493a913b0f822ca47de86210c5218748be87c316ae1edc7d189cb13c2280477987b30de21be43bd8fcd1d4e065c0b48e6b0f722a745038a5d1f624924959875d1dda38dc89e89fb14a6391c7e88a6d1a6e293c77789c714d2277481889f71dc2395c8148a4b14ca40cc75a8dd5161244348c98d0d23ea0d946de8393067236b462b92ad0ae215cc88b8b2115aa42cc05f80b9252a2cdc6e781ab07ae29d46488b0505aa462458e82871ba22ccc8bb8b0316322cbc8108f8700921ebc212921f0e824ad28c9c1970f720dac932877b1f9a1be43788e8b0f623a6c8bc81b9226e464c6de834f067636b4834857522b23cec28d85211d02429486385810bae3712753c36b0ae215cc798513b9e723a6c7bd836b06da0dbc93280ff0d4a485c7958d4522763ccc0a287c30ef63f343db8e9b1d060bfc1b48ec7066e1ecc89d91790f6209ac3538ea70aea4a248b183cb05aa0a1c6d38573017e02e47ce809b1952462c3d784bf084a3cb4853858702a604e487c4ea79d3609ac2ba8fc49e731bd43d94f7b9d363dec79c8f499d0637ba7bdcf7b01fe3a6c1358f2b1e723a0c1b287b70ae215d485983cd1ff13ce637a87b29ef73dec86985750f6d3dee3d98e8322f203fc352921704d63cac6a286a705fe1f0431087c31ef63c9425f85211e7242d43d790a3257e117c05f8cad1eea0b541438da70f6e33c42ba8f949ef703fc13582ff0f8245f47cf91590f6d3cae34a86a51e563dec7a48ea71f023a043a38f949e931f343ab87b91e92327c3b78f2b06d643dc8bc86a50d2a3dec80e8d4501fe39ec83e87c29ba7045c6d54e7b86d639ec7ec87b2993f1ee47a486a50d2a3cac7bd901d01fe327c85485710f6d327e87b86a50d2a3cac7bd901d037e3cc42b987b69bdb15cc3db50f781fe3cac35286951ef6407485585710f6d40763e681970f7239ac3ab926d1d4d3dee3e68f7b0f7216843db4f7b81fe) (ReplayFast.packedGroup 6 0x43b28fdc7b5256a4b1c3e5836b033e1ecc0458fdf2326472c3d7920d23f61f047d4830124ce42b48718e7f1dae349674d83c11a4a441c1b44fa9a58e1f2c3da808b256a067c1b591cb0f5e1ecc37a8ed6a41b118c3d98d430f6a4ad496387cb06d6067c04591d11cda419478490770f7648343e18fa9230a37e2906cd430f6a4b1c3e590771c324ad40cf90ab0f761ecc1b5808b23a20a841928e72a0cb41943e54fa9833e3e1414f842d1bea067c7c28f43051e3ea26e6c4bf085237e2943d00f250e373290bcced2175337e66f9241244937766ee87c2a39324244858d33239139ce3da819f1cda420c8d983c11ce605fc90b8ec5239e4832808d03920214b1e2ba87b69d131ecc25f8e891bf14b16150832507813b5e76b8ed4a5872f8c6f9905ca2cb3a0c1138f0aa1973aec3e14e719ef63ef66e68fbca49b49342e68ea49c1b38343e652b5a56a1eda90ac4bf2429364e8b68dab1ea239526e2c4571e5d4ad62b887b50f764ad407a9216a56b1ed43dd819b0ae63cc47e68778a3271ed408d836d1cf9459e3dd8d4322cd3986731901517ca408c6f9d0ff1be63982883ce83059642428a4d149220d3a9e8128dda9de748fc6dd8ea89cbb40ec35b50f98c423aca80dcda72482449a7eac26306de3fe26eecddd0f5d397e72f8fd4a06f397c81b504fa09e406a80ad04f2029398673090f89be337c472e518ba3163972776cdf11dd938e68c58eec9bcb37944f14e4d9bca27828afd15f13c139167228e4ca01f403c71c4e659cca3bca731ce631d4d37566ea91929cbb397495a4eed9dda4ad272dce5b1b893f467e88dc49c9339246c94cf9a2f233e292cc6f924b1394e6758e52a37346e43e64fb39a863eca7abc4251ead33366758ccca4df0a649375255a4aa39c2735c7a51cd536266c490ca9b0b1a3c6c24d519d0608da690cd210f9541069329040a117422c3e04c9999321f2a715d2651c5548963e08b2b244a3542686ca6513ba34327cbcbcb25362f32826cb3724ae2caa813cb49204e3a9c5a6904d1de63b646188f969f030a343e151e3a09a3bca773cee72325381e58c8b2116722ccc6d8cb2f1b613d4678b92a49c831f1432f84a11c6939467288e411ea13ebe5e58bcd0cfe19e43e84d2fa416405a7cccf991a5e3eba6e7cdcf232544e689c8734a3af195c8eb4fd79fae381c8f18b4ca24f1f0c5ab91269cef1f1433b861d1ced3d5e6fa84291eae1f0a6e8d1f31b52327e484845d1215395e2b887ba9a1b27dc73d50259b9a3ef459a8b4b168a39448128f519d4e43e47a84ed79e4a3b5c6fc4f27940e1ecc7788f26a2cf20fc87651758f722a748ba905322cd373e7708ee69c8f37c477692b514da40f4822902f1dea457c89e8e471b26271c4f189fb1fa2371453490471d6a373c6868b231c5e27744fb8e57193e299482c90531ba23e0458f92a51672483c825913f1ec6405c71c8e4520be2424485845908b64592918d05f24614b061b98ed499c71b942079158a4d72d5467a926a9b5f39146d74ddd809a3772694cda91a7a416a693c7c316ae3e1c9524deb96ae3f5c8008e550f8649046f5516b9c8e364a92cc6f10eda46fa6aed0b910564222893d1b1254934569208dbf20fd3e5e7bd8b45252a409488b90f9220a3ec48118c6b23a63e5a6bdcda91a7734ec69f90f4a3431f0c37e91a0a4d72cfc95251a98f822a748af89e123161ee495989fb1cba4ad453690451dc23b9c8c991191c8e364c4e389dd13ee396c6e28a69208e3ad46e78d0d24ae40f476e8ef5165244347da8dd11f022c7c9078b3320962d3c89f8e071ec6405c71c8e4520be24f449d847708ea44ea6f5cdeb235236aa7cbd05d1f2e40e26aad05313ba41644fb8e7b14c93b2e9438eca9b07360c8254fb79212242c0538fb69c3b44647238d93138e27744fb8ef113de38e42c38e45127a417a654cca923f13e4609b8daa9e4f395c64f8a651e4d35c67479228999b333468d8e529ed309741318f689f6f242448591f31a663eda888d2411b7641fa918ce452461341e68391109a971f141448d4aa50f4a1c8254d839ec644fa918d04b1b5f38e4943cd37227d335e6c98e471c92255c924905e9f1f3e3c3d95125a04e3a9a905ce451c7149a64ee8e58a01b411c72c4deb96ae1f0c6858f17200237aa6fed02d24353bae81e913d1c8e364c6f289e123163bb495a8a6d1dde3bd45918e2f20be391472689dd1c723bc472b8c9f14ca41648298dd11f022c7c9528b3916822cfc90781eb209645a489f90191ec5459e80b8dd11ec63e0489f8b1f2096459a7c7cea51f1d46f63e687a5237932ee6e88f81163e483a850cc9f140e395a6f5d2a51ca9459e59c920ea2d31ebc82d8e01001e004c3e7520f9b9a2cd47de8db1969e36c27e3cfc70f5d4a2e7c089dd1f6a37426d8ce0724ed3e5e5f28f969b730bfc3e550ffa04a43e28b7c3cd06c53c9e618905920a637447c08b19165e2d2c72892771cca3a9c72a8ef32092309c6128be51e4e40d48b78be3202e41747b190f9227e390482590549c1b38347d84e599d6a486c8894d2d9d6a486e6e78d0ca2eb27bc8ba89eca2771f045948fbb227549d63e08b29252649d26fdc93d1bf624ea89dcb33227540866e89020a0fb089c7274e7b9cae327a80eceb520a6373c6e88d0d204149be937884b0eed326e4f78c9b13d9)) (q (ReplayFast.packedGroup 6 0x1eb43dd87b50f521f2c3d9906106de49940cd87ab0f4a1f3404580f5223646dc8958f03028e33248d981ab0f721edc3bb875b0eba3aa474487af1eee3a041c68fe31f8a02fc8398e9f00863a0c3e092691e4a130425b918724a63a2c8348da721ae117422b8f2f1b5242142db87c300d646bc8354f778f6a4ad43d687bb03361ea43e5836d0f6641843d287cd01ea3c0c3dc87ab1d523a2456a8a9d14ea297450392b31dda29b48228ee11dce40f476e8ef50f6e3e8c88d814713aa457c4fd8fd114d2411c75a921b164638bc93287770eb63f341b7808b225637ec89e91b7035605246648e6718ae31a47068f3b22c63ddc3e08b2917ba495c7eb8d4f1d3e03046808e911cea439465692ad24822c745998b4f24ee2cbc58c8e371f6a27744e38e491f323f1c8b48ec7056a42ea680c7b5011603046fc91cf1f0a03ac6748d0119fa425c1a990ba9a9f4ad43d68ad50f6a1ea43e587bb0f4a1f3407a8f03153a066c53a8a5d0f56281c3d987b925663bb453690451dc23b9c81e8edd1dea1edc7d1911b028e27548af89fb1fa229a48238eb524362c8c71791630f82495c7eb8f3b1eee2f7459490611d523a2493287770eb60dbc045912b1bf644f48db81ab029233247338c5718d2383493484b71d2239d483492ad163a2ccc5a78d4f066e0f5c8b48bcb1f3249dc7248b2f138e4a2c58c4d4fa56a1eb456a87b50f521f2c3dd87a50f9a3c0c54e819b14ea29743d58a070f661ee49598eed14da41147708ee70f6e3e8c8af89fb1fa229a48238eb524361f0492b8b29163a2ccc5a7903d1dba3bd45918e2f1fae3cec7bb8bdd22921ebc93290610eee3f3489e836f18d2315c7338fb1222e42ec1b48ccf1d0645a48428f991c92271c4ee8fb51c6e2c645978d4f222249042db8caf24221f0a754d2b50f5a1ed43d487cb0f761e943e680f51e061ee493287b320c21ddc3ae875b0f5646dc8d9819b2236051c045912b1d523a041c683cd1fc63f1474f8e83225e497c02687c31b9a1eba897c7b5011602fc3db87c11aa249a479784c10a92115c74590d69d534ad43d68ad50f6a1ea43e587bb0f4a1f3407a8f03153a066c53a8a5d0f56281c1b687b30f724acc7768a6d208a3b8477387b71f46446c0a389d522be27ec7e88a69208e499483087771f9a0dbc045912b1bf644f48db81ab0292399c62b8c691c1a3cec8b18f770f822ca45ee8ea91d3e102c209840f0f5e44bc76383d7022e2f2c70f8cf519f23e04872512f8f72281c49190bb225e19fc33c8cf323ce439490290f29d531ed495a87a90f961eb43dd87a50f9a0db43d980f51e763ddc5ee87ab22c62ca43e08ad51e062a740cd8a7514ba281c3dc92b31dda29b48228ee11dce1edc7d1911b028e27548af89fb1fa229a4823926520c21ddc3ad808b225646dc1b78e6718ae31a470692691e4a12fc25b8e9120d23aa476383d7179633d2754c7af256a1eac3d487b50f961eb43dd91630f821e943e687b301ea3cec7bb914924ca41843bb8fcd03361edc7d1836f011644ac6fd913d2236051c4ea8a75140e46dc0d5814919923c0c4918ad51cce315c6348e0d14ba42ec1b4912f057633cc741923f21ca42146dd8cb100863aa475185b721b646bc3e14d518f6a022c05f87b70f8249a479284c1096e461c9298e8b20d247e486b9089210a1f0c2db8d7ca4d345646da906899eb297481e8edd1dea3ad490d8b231c5e37ec89e814713aa1ed40cd84bf09823a447e381531f32369c8fc8e4919ea2d544e38b3f24d144be5ee8bcd153a1ee49598eed14da41147708ee7207a3b7477a915f13f63f4453490471d6a486c5918e2f21760da46678cf3058247241618cd7225e271c6a889dd040a07f47da8b57167e4082883d149220d4ad63da92b5033e1ecc96391790a6e446a963c7b501164b1c2b987b6a58f1ed495a92c70f960dac0cf8fdf2396395c18d8ee49caf472c96387cb1cae204c3e0826b04c645243da92b506d6067c7ef8e6d1fd21ecc7c18f9f1cfa48341e08ebb0f863b9469583ab231e1ebc7908f7c9caf472c3da92b5258e1f2c1b5819f1daa343c7ef8fe90f663e7c73e8ff91a3236ac79487b5033e0dac7c183c107561edc72b915901ea47a27f4c7b5256a4b1c3e5836b033e1ecc7c191cb1f3e39f4906828f053e3fa47fc82ff0f8239fc32f808b1cda1edc8ac8e9f017a33c46a4511ba2361eea7f4d14910263fa28c7c7cb231e369c65687b722b2103c74f87c104de02f28c7d06501ea1eec2b887b6a3971ed404587b30f6a4ad48e591790a6e463a8e5c7b723961ed495a92c70f960dac0cf8fdf1cda1ecc7c1919321c6452467390ad241a434c13782630f824b146818caf0ae21eec8db918f01ea42647bc8e729a071edc8a48da7074a0ebc6818e2102ba44cc7128d051a4a37e46fa80eb01ea459a962d2c52195472e3da92b5258e1f2c1b590e32292483473f826f0f81464e3da92b5258e1f2c1b5920d21c645243da87cb06d6438c869826f1efe1f0273ec4ef1cfa15cc3db524b863e492a73ec7b5256a4b1c3e5836b033e39f479287b301163f7c736919323961ebc90691fb01ea3da41809267215a339c871826f04c61f0473f8d251bf210a47ab87c3195e3b249624f698f761ed495a92c70f960dac0cf8e7d1e4a1ecc8e587af241a1bd418090e31bf23d5c7b487b924f6) (ReplayFast.packedGroup 6 0x1ed495a87ad0f76066c7338c690f561e943d48c571c1a1f3467689d5252245e41aa87b31f061edc7d185730f961ed43dd90ad14ea1edc1bb8ce721c6066c56a8e9b14ba248c04591b721a6098c76a8e6d034a0f445ee8dfb1a2632f43dc8a9d1796471c723515b8f6a4ad43d687bb0336446c95a87a9252249941aa915b0f5e34448a48f3b1d021edc2b987b722921ed495a87ad0f761e943e692911d363f8c8db80f5009a46cc0d28f3f0f821ee432b86511c6236a441c85492471344668885730f6d35462b987b69a23456c3d787b5256a1eb43dd87a90f9603d46888e5384de41ca688d2b50f5a1eec3d287cd0f6a46dc0d287b925223a6c93287a901ea1ddc3ad8e3106aa456c3d78097225634443e092b50f5a1eec3d287cd0f6a46dc0d287b90f521f2c94887b301ea46cc0a2835706aa45e40cd8ced1d361a941358c991e763fd47298e811aa2392a688d2b50f5a2b543dd87a50f9a1ed43d591b7034a2a7453a8a5d2522281c3d987b925663bb453690451dc23b9c81e8edd1dea33b44ea87b71f46457c4fd8fd114d2411c75a921b164638bc3e092571fae2ca43d487cb06de0d548ad87af012e03d48958dfb227a3a6c93287770eb606ac0a4814506960d5c8bc8d110336399c6348c571c1a2f74904838d06ee0f447f18ff51796010c9348f25240a39d492992ad1b4e2c745998b4f24ee2cbc58c8e371f6a27744e38e491f323f1c8b48dab1dc607e40ad9101225a1764711520997ba48243e092b525223a6c93287b50f5a1eec3d487cb0f4a1f343d980f50eee3f348db81a50f7238c40d5915b0f5e025c0a4814506960dbc0cd90bb23f21f0c31090bd247e0adc33a82bb1b7636a42db90751bea10b47a18ce9018a010c3e751f9a56a1e949488e9b24ca1ed43d687bb0f521f2c3e687ab0f6603d43bb8fcd069642ec1aa8f3b15aa46dc0d28a9d14ea297450387b925663bb453690451dc23b9c81e8edd1dea33b44ea87b71f46457c4fd8fd114d2411c75a921b164638bc3e092571fae2ca41b7915b0f5e025c8958dfb227a1d6c0d58923029205148bc8d110336399c7d88c6918ae445c18e806b23f23a7c02180b124d248847c38909098239d46638691169a335c956801f179a271c58e8e0113ba2ccc8078f26a3f31ebc03580c119fa03ac8fc82072551482695a87ad0f761e943e687b50f5646dc3db88390f8206943dc92911d3649943d487cb01ea1ddc3ad8fcd1c6229d454e835522b61ebc04b912b035646cc0a2834b22f20dbc688819b1cce31a462b8e0d15aa33b452e86970d462f3490490bb1d020e347fa8f3f24d23c942749187210a422486b8d7d0b6e1f0c18e806b2441482659487c1140e1ecc9598eed14da41147708ee7207a3b7477a89d51f46457c4fd8fd114d2411c75a921b164638bc6fd913d12461ebc04b8e9b24121f0c5aa8e4709ce130427490850b6e16f47db8cc719ae348c4e38b3f13ba444a723cb550f86281c3d992b31dda29b48228ee11dce3c4c6fc90f312ae108c27d8e46998f1ebc04b8f25240a39d46e38dab02a6331c6d38fbf21b60ad40218ea2a4131ebc74d831d00d6488474f84e7018237e467e848b241148863e087b324d23c9427492051cea46bc6e3922121b5456e94892b51d361eb41aa87a90f6a456c3db8573232138c63ae8776a3231ecc25f91791fca1eec0cd808b01ea44ac8c891cf1c623a247a18ca90f85456e94892b51d3645e43d984bf0f6a1eb43dd87a50f9a33b43e0840f0f6e456437086db22b61ee40d291b699db1ed495a87ad0f76066c0a3911aa5234ad494887a50f994a4694887b519da067c95a87ad22354a469488ea924ba1ea495a4d4f8f6a022c07a8e9f21ca39b2948cea90f6a33b40cf92911a9e1eec3d98f8322f241ac3e092b50ee6484c88e8415248645643db52438f6a067c3d98f830f761b8436d915b20121ee40d283a71e0643ec06e83c0a23b1eec3e591790f6a44748db90ad21c6339c0d292430f71353e3d692b4a0d71ea495a52919d524ad43d487ad0f561f2c3dd8301028e4a448564ea98f6a33b495a836b0f521f2a910ccc71b553dde6d3814d237139868a18e6099db4ad43da87ad0f76066c6769179223533b63da92b50f5a1eec0cd911b19da4ad43d487cb1eee0bfc3e083011f3e1ed43d687bb03361ecc7c19061223a10548ac87b6a23b1ed43dd819b0f961ecc7c1835905fe1f041808f9f011603d476a8e6d20ca32f43db91cf1dca456474f8ff50182098c6568cf9223933b695a87b50f5a1eec0cd8ced22f2446a676d2b50f523ddc3da87ad0f76066c3d2911b0f960e2c1c887b506de499417f87c106023e7c3dd834f0f6641843d981450f6a066c3e687771f9a3e9c85d81ab037a1edc7fa857322b23f8c79284bf0116494c3d780bf008633b467e8da719e60ad475180ea9eef4ad43d487ad0f4a1f343d58f77215a4a448bc92b50f4a1f343da87ad0f7648843dc80f51e05488695a87ad0f761ecc83087a90f961e943e68f77215a438c673924304de1f02921c7bb0f661ed40cd8f8321e6141428381470f6e0ddc2b992691d3e103c04580f5236e098c3d78ed51cda0f341e28121022e439467c8dab24861f0a7bbc7b5256a1eb43dd819b0f663ddc07a92209eef3ddc7545291a5220f341b34fc593de27b494f8f909eef15cc3db4ea9a56a))) (q (q (ReplayFast.packedGroup 6 0x3ffe71b92749a77145469d4ea1a0963b7c9248a9e9aab2ca481e8edd1dea39348c58a6d208a3b84773910d13f63f4453490471d6a486c8268fd71b5a384c6aa8eb8a51f3a0c113928f1d413c7e78f87111ffd49be1b183671d063a6c7504c978f623c54851529fa53e1eca6ebcdd70f653d463e18b571ea1463649e918d12753a8e3dd80ff1e0535e63da80851af132466d88e54a2eb3ae48ba508d83a202448464db196422c6459b8db0a1270744048909299fb2cd459991d91631469e8d387ca9fc33d648ee4f979db63e5c3e64f7f8f8a195c7bf526b851649aa664c5710f6d39a614583c0996f15c43db52bd8f6237fc04792bca4f30c9493c4fc98536369a821d0831ee13ae63e08b29255a3f6a6c5d22d0f5d3e3e89e916b1c9a27ec7e889c713ba27dc73d8a6b14ea411a716cda7254e38b26f0cde10f6639d47c78d8b1d7138b60a98e2c99773dec7064d479a7e351c86a4e438f8a089c7215051a096414465d503597c640d48218c311f92419a70cc32b06360d9a667d0830a8242d2918c3591c05489688c916b1c9a27ec7e88a69208e3ad490d89c713ba27dc73d8a6520b2414c71b8b1f1dda29b48228ee11dce40f47778ef5164638bc8268fd7244a483c7ad9230a27344e47154f7d9a2e3df284ac7e51cd9353e1358feca37746ec20591e699f733ec3d951a78602434a66dccdb19c2469c143926a9feb3fbc6d381532169452e65690b49ebb0f0c1b44e059e4a37fc70252bd8f5e4af4851507ba0f61f0a774cee90f61475e22591d6a56f441c95b50579d3641ec8fa91070f893f3e89e916b22b6462c53689fb138e417c90589df13ee396c53490311dc23b9c81e902f1dea39ec53290331d6a486c5918e2f209a3f3c7b1905720a638dc58f920f209629d489f4d5d8f5e012c00a8ef69ec31f047b08d5c99f31ee43288f2f0cae34ec8ee50ef8f661bf421690ee9eef027405f4f678f723f746d4875d21d14136591904c9f571ee47d58f671eed36be25e87b5032e4742917c7bb032e3cc28f5c7cb061247aa68bcd17245e0d92936c6f524d9468e8ab8e8f1e8d3e363e68e0d2222483a814ce830c4e0d82807ce9f08c202e28aac119026940565a49017224a3d8c80a913f17ca412c8aa9022a5233ef4948510593ee482c4ef4f91a53a3e427e5cfcb2209455687f8fbd168941c61379070a3db045c8f64d2fa0b2415c53b8f631f4634ba77ccef91c05458619191609c93457c71c8a6d208a3b84773903d205e3bd44fd8fd114d2411c75a921b164638bc89e8f991c92271c4ee89f71cf6299482c90531c6e2c7c9528b39241e45548258dd1201d37567768a6d208a3b8472689fb1fa229a48238eb51baa40f476e902924362c8c7178e4513ba27dc73d8a6520b2414c71b8b1f254a2ce49078f8d2096468c6d7511b98ae38326aace37138e3552843c5d7210d493e6e58daaa4af1f0c8d88b571cf629ac823902b1dce443453290591d6a45fc90d8e3724ae449c58f8b4d222a478c7b1924e9abb35743e0510598da441283bc09b0142369a95ac7b501164ad43e290770f7603e488d87cb19f23d748a587c09ebb446c3e592b50f8a09ac3da911b20ee1eec0cd8f5d1daa4ad43e280f92156438c0998ff499f31ed488d87cb20ee1eec0cd8f5d1daa39b479292b50f8a03e4855917905120a4c14b87c319f2438c7cf81330f6e45644178d4e99f31ecc37e825919f13fd63da911b20ee1eec0cd8f5d256a1f1407c90ab22f23fd48f087b69ebb1ed4045911b0f964ad43e2826b1eba15cc3db4f5d9eba4ad43e290770f7603e484a8f47199e1ed488d87cb1c3232dc3d98e6906de066c8558cc9017e3f8467e8c9101d63a8c64b91ce9ebb3d743da90770f764ad43e280f90f6639a4932926e9ebb1ed404587b520ee1eec0cd92b50f8a03e488d87cb0f9a1edc78187b90f6639a47ae90ab22f2494c6a58f251bf2484c7c285050f86402c934914b0f81402e88d87cb20ee1eec95a87c501f209ac7fa900a9a971edc2b992b50f8a41dc3dd80f90f6a066c88d87cb1a9609ac6ad52539eba1ed483b87bb03364ad43e280f922361f2c3e687b71f4629d47818a9d0f720dac3d98edb1cd227546349265215645e456a8c5717be297414b877724a63c949098587127a3c447068e471aa2248a788d2530f6a446c3e590770f76066c95a87c501f242ac8bc836b052e1f0c79287b30f9a3c443d792651cd21ddc78187b91b6a1d6c3db8f5d244e45641358ff50f8215cc83952538f6e15cc3da90770f76066c88d87cb06d6499495a87c501f21ecc73487771f9a494a7aed0771eb942be8578daa9a33438c68c8ff8a007445c71e52538f9a1ed488d87cb256a1f1413580bf06de494c6a58e9d1eea44ac801834d2175352e3da911b0f960dbc95a87c504d6352c9298da69ebf36a42238f5e9c1b38347335027a04e399a79ccf391ccd3ec67d88e669c7b38f47334c9d993a1ee2961d1431cc641245f292c32311403e89f900f1a6d446e2ba87b6a49f493c8124f5da56a1f143da87bb028e3d7295ad2b522361e943e64d13a3c64a465a58e60a31727ec8c5515b938e379288dd11b0f6a456c0cf929101163b547368d13197a33b47c14c9584ba32527c1c31b22a533b62ba87b6a237456c1de9290a2b71ed495a87ad0f76066c8ad911aa2a7454c3e5515ba2b6) (ReplayFast.packedGroup 6 0x1f148e987cca0ff41fc6ef87cc997732ec3e651dd8f723f746d48fe721a93b361488ecd23b934de89f8f991a6d40b68af911922d6271c4ee89fd1fa229a4823902d243638e45368e3b208a40bc77a902b1dce44345ab87c31e2e3d4472c8e37153e45fc924905f2415353654e8a071c261ee4924905f24161ecc95990171ec644fc825901320aa416c9568dad1a9a3b0275bd0231d6d34de9058d369d6f398475b904e9e9b32a47a650758f863aa437e90749f0734348294e498f6612f47894dd59baa392482f91691212028c4855189a3123792942c75d0ef532968bc83649e0f103c783514b810a452c05f519999ae331c8cc8ca4a00730c47068e550f1a400a65bc7c10816174c67b51ed875a47b46d54fe38f6e3f8c2b687b49fc73f8c3e586f50f8a1eac65b90ab0f6e14ec9428f831e4a425c6fc9213248632a43d791731ca647fc3e0906f22b2189c8be8d570816452484890cf1d123efc6af8f22a2e715cc3db4f839fc61f2c3db90630a763e0c3d7808f0ada3afa7c1c6f51d21418e3e290630f6e45ec7e687ab196e15dc7985063a0c646cc7c150638f8a45ec7e686f520c649943d58cb71e6239048c891730f821ebc8ca872b1e821ed477187b71a423e0c74091f71d163dca8cac7c522f63f343d58cb71e6246448b987af1c821f043db86f520c649946908f831d0247dc8ca8f8b212a379c7718e8b21ad3b8e9328557208542563e2919122e61ebc93287290f6a410c3db883921ad410e82190832129379e8bd87ab0f6e3f343da8cc90ade3cc278dc1971e3544068808de71dc547c68f88ee2a5634ac47714de5a202379280fd101203d34468808d109a1b440468652b5a56a325a8a8d1511dc533ee67d8ee2a20b44048824feb9fd63b8a947d28f1dc549be9378ee29a8f4ad46a34f619ec23b8a93cd2791dc5475e8eb8ee29f9f44047e74cf9a56a33e2877d0ef1dc53ba695a8ee89fc34ad47f04f8fa2023e3a7b3cf671dc548967719101244946368c68ee29bab44046ea51c3a3863b8a905d101241539168808e44a2d744048b54e419c823b8a70ed1011c3946a688091a89dd744047755145a56a45127c4cf891dc537b66f68ee29ebf3d7c7715079a56a41e291ed2b524793ac695a8eb0a3bb4ad48ee4ebd9d7a3b8a7adcf5b1dc5494695a9250a43f4ad490f4de39bc63b8a945d2b523b946ae8d58ee2a46748cc7714e1b9c363b8a915d22b1dc549269248ee2a12f470c77151c1a56a47026c2d2b51b0939e695a8e789fe34ad47f84fe59fca3b8a8efd2b523bd383e95a8e0e9e9b4ad47a651ada35a3b8a8b9d2b522e546668cc8ee2a02744048095019a202406276fd1011dbd3a467f28ee29fbb3f747714d019bc63b8a796d2b51e593de67bc8ee29e1b3c347714f19a56a3c6278ecf1d1dc53c8e95a8f229e2b3c547714f079e0e3b8a789cf131dc53b3e7678ee29da74ad47694ed1a56a3b42761cec31dc5490e2108ee2a23b107c77150dda56a437270bce171dc5435695a90d4a0d7128c7714ea9885a3b8a654c4251dc53a2624f8ee2a32312847714fbf890e3b8a889c44b1dc5348e2248ee29afb4ad4151518788da3b8a954c4671dc53c9e23f8ee299af11bc7714cc788d23b8a852d2b52149428e95a90a2a44349348454ce989de13ac6fc507b9d361bf483d5043a0861ed293ed1b324fa42ca950cee31a864a827a1d14925563fe2708d2b51c2148fe77187b30dee10b46fc50bd837a0f3474a4eff86023bfa652cf2f194947e608b8ff49bbb3b8c6fa842d1bb945560a39154a0ff3b6c83f87c49cbb39748664e2382fe4362896ce990f853f261e08e691f91440695a89549dc74ad43d850e1a0a6405c82c8f6314cd3c7e78f90e0a4ef3a0439b90aca56318a430e8f1c9e971ebc7a592b10185482640783d10f72382c3e652bd8f6a4af476a4e4b875e0c9473452398f9a19dc6cc4fe38aea1eda79dc7bb034a42c26adc19d1d5d396e7e88e5b14124acc4fb4e079c6e381a901cfef24053dae0a78f6aa05340a43d28d5a9a23277c7d1920aa38f1f143108f0aa0a345e429b90b2a07f45e46f04db58f6612dc6da4de59dda44f48b5905f1c8a37944fd8fd114de40fc4ef89f71cf629ac8188ee11dce38ec7778ef5202e3d8c53390331d6a486c5918e2f209a3434828901fa07e405c7b1913f203e3e8c53b52c38f8a3b6c5ef92c29bf71bf472187c2a3e311fc8f84ea1a1e615fc3bc4de79bce482c80b8f63227e3a828dbc7b90eae382c28e90e89f0732dc8544ced8f8a09ac1139236a3133cd46d34e67998205da95ad2b50ada1eda913cd871b1a384a67ecb1f19f9354674f804d2109391e3dc85a11df933ee67d87b29fab3f543e54f119f9a1dea6adc757064a3a6c3bc500b8f9a1edc3dc85a1035d337e74f80569c4f1ed48418e269bd741346f55281a56a4a0295ec08b257949be74a926e9feb3fd43da4cd999b2337a78fc7131e3d38b671687b4a1ef43dc3e6508da11a1eba936d26d0f65492e145924a9d333a643e2500f9a86403a7c2c7cb04de3fca6a5cfa322b5494e72a9015a53e3c5c80a50f19a86452423280b89a5f3a0c7014feba36606947f55109969639928a4d14922121f128fac71723e94416823903314ee29947d191051cf534367228d0d1a5d3db63e2861f1ed945463d9842522a243c267dc6f919f5)) (q (ReplayFast.packedGroup 6 0x1dd437c8e9b1b423c443bd8dbf1ac64adc3e58cc90f7632740a389d5140e45e475587c318d21f1411387b723123a2c4918f31245e33b41358d4f03721ee474f828725661d5c88187cd1f4e15b476d8ef914ba485494651898ae61eda946cbdf0f96332456a8c570f9a3834781928d153a3d6c8c4525fa4be350c95b87cb19921eec64e814713aa281c56a8c5722f23aac3e18c690ef63c443ba8da10df23874113826b200606e40cb87b9153a492495992850eae44f43e68fb11f4e45ac76d8d45222e29d41bc8fef201e44dc79284b7097e12f465f87af14ba4afc6d38dbb1e9636a40268d5517be40ec72e513784d633243dd87cd06f23fbc8078e810f6e3a6c6a1857322b202fc7cf8f2722ee3be41b791370d421a6c6d38dbd1b7646d46cb8da89c3b4adc3e58cc90f763274503814713aa36843ba86f91c26457c71c8e3b1e221dec92f8d43028a052456a8c5722f23aac5ab87c318d21f145ee919112463cc491781b91cd61edc3dc8a9d0f9a3ec4706922b24924acc942911722d63e3c4fd8dd11d6a3f4470e905f243629bc73d8eef14d63bd48188ee11dce41345918e2f1fae398492d87af1952460c85392510b0e35a486290d520fe2c746ff8d2323fa29748ac8d0d0db6381a92dc6f91c26482c915916b1d161f344ea8cc915aa467c92d808f20e215b452e8d0d20a638dc67e8b4f23c6498c8da8dbd21ee29d480a52638db63ae427b911104c6498a730c7cb19922b544918f8f1d6a486c82f84bf097a32fc3d78a5d24b6023c8388d0d255a2ca48298b1d1c6e2ccc75c8b19169e2f2c5e68b2f23c60aec15e8b4b22d229d48098e60a4bf33243dd8f1124be070479885730f6d497e92f8bdd0f8a4adc3e58cc90f7632746d087750df2384c74d8f110ef6051c4ea8a0715aa315c8bc8eab0f8631a481987b9153a492495992850eae382464c913d1ba21f347d88e0d0f6e1ebc131910704de45ac88b919f2222271c2b689dd14ba29d44fb8d551cf636f45328ec70ae64164491902ca067332491785730f6d326692f8bdd0f8a4adc3e58cc90f763274503814713aa36843ba86f91c26457c71c8e3b0ef6471456a8c5722f23aac5ab87c318d2492495992850eae382489e89fb0f9a3ec43db87af22d63f447818c99222e3a2c92d89c714de2a748be856d13ba3bbc52e89f71dea29a473d903114ca3b848198ee71d6a486c5918e2f1b264a2c6d48ff11a7a34fc290851d22b243248344d93a09a1ebc92d919f19921f347818c3115aa35a4949907f163a29d47da8e371b2649d408b8e531bba117c758525fa56e1f2c66487bb193a281c0a389d51b421dd437c8e1322be38e471d8e9b1e221dec56a8c5722f23aac3e18c69044e03fc13590030372065c3dc8a9d24924acc942913d13f645ac7e889c714de277492f87571dde27dc14382910f9a3ec43db8fa71dea39ec7cb911714ea0de453590451b4e411c7708dbb1d6a3b9c6d4921b209a2c8c7178e090f5e496c900856d25262f7c77c8a5d163a0bfc7da8ffea4030a4414387cb0f9a33243dd81b904d63e9c1bc8da701fe089c74d903b059242fc1a790d302ca44dc6de91b51e963a7c72e4e09995212fc7968587214d39766dd87af1e96496c0268f2f0ba241a4844525fa56e1f2c66487bb032e1ee40dc826b01fe3aac3e18c9d044e1dd437c8e9b1b423c440a391791a9e0b5473587b71f4e1f3474583cb05660da492f8e5d1f3e0e2c3e0919922fa429429084f6a007332479885730f6d40b63e1836924be3b943e08b292059327637a87749ba337443db4e05a2f238146fc52b78aea1eda82bcf871975353e6a787c49e8b3b043dc4de18f663aa46f04d839b063ef272cd055169639626c8cea921493c9e79384ed1b213c9e7938f9f10763e12793c7b30dfa1f0c37a8f9f0f821b9c8718f271e8a45e482b4f279f3e1f04373819d032e2ca486987c517ba464449186e71f3e1ecc37890691b7a1b6c73a86f90f723a9462b8cc915aa2a7450392b31dda38ec924913d22d6384c8ad89fb1fa229bc7778ef5138e1bd437e8b570f863a6c63484f509da275485389dd1f1e32a479389f71d6a1ebc73d921b248a29ac8b690311dc23b9c886904d1fae4adc8a98f170f6e29d45a6856d193a43ac2b391e314ba400c4858fb520be38dc9058cfd20294ade37c87b90db63a943e6875721d61eda7a2cb2919922b540cb8a9d140e1ecc3dc92b31dda38ec924913d22d6364437c86f11c26456c4fd8fd114de3bbc77a89c70f821b6c73a84f513aa27744fb8e7b14d640c47708ee7221a1bf43e18e9b1d4a429c65487af20d236f437a8b571f3e49148b686e70f963d1485690e319922b540cb8a9d0f72281c3d9819d18d2434c3e28bdd256e0da468d8ec71c1236ac3e692011e2e1d5c8cd91d31f26156c2d08a5d14ee40326c8c1970f7206746da8d910f823d248344d91832e1ee46da819d1b2249c43e58f491d0d36466c88774a4e3065c3dc819d24ba1b643a492710ef93b8e6a190aa9e833f348d99260a32b3c4c3e1524f8f5e1f2c6ee826f022e493a900cc571c7a445c3e58e5524b61b9461852a79b4e4a9c90051ff8f9a3e4c42390dea2e705140d490b2a12f1ddc42487789e373c6c3dd504fa4de1eba75bce631be63ada72cce65258533560528cd49c0f414c5958e069bbf2f345e582a9056e) (ReplayFast.packedGroup 6 0x35ac6b887c4a04f1e8c37a87789e233c4492f5049969e478c5a5912520922f945a2902721fe38f482e9035222d349e89e916b1c9a38e471d8a6d1dde3bd44fd8fd114d240c47708ee71c5e417c72291051d6a486c6f28d27194645a2909ccc924261eea88dcc690f561ea43d2911a9cd73ccc84b515ba14a350c85452a386d61f2a955d1492556438a79dc7bb03323cea8cdca5d0ab6296a64ecc9d1e2341843bb4e158f7214143ad90eaa273365489c8e149dd31d74774851521d53aae3d28778a56f15b43db51d987a23a62886c9dd13f93ade8a18eb6a54b17447ee4cb999fa36c465c92a4994f32c46538ef69c5f38bc88691d916413b2e8268cfd169e2d5c8f187c3163e4a7c78b8f511d95497e3d987b7193a15b43da4c9d8eea327492f87cb256e3a6c37a8eab0f863c443e2822706ca332407f826b23364abc3e6519b9e221f1464e8cc9256e3abc8cd92a29e2332746648f1122b61f347358f310ae61eda8adcf1119921edc8ad85731e61456e6648ad5193a497c3e592b71e362a7450387b925663bb471d86f10df2384c924913d22d6456c4fd8fd114de3bbc77a89c723361edc74592850ef63aac3e18e9b0dea3c0459487c118ae2d5c634919f044e41ec88f907d06ca3e7c4ea83391d8e27746de89f7236a39ec9568a6b221640c47708ee716422cdc6f791b3037606ac1e68a75208e3ad490d8b1d166636cc6df91d70f5e3f1c1358f95011e35140b491c914ba15cc7da89231e7e02e471b8edf19aa01247de90569b6729d43e092ad044e1ee43e58db323221a84353826b1f2a35148be8167211202fc2e88d9d22ee36a42a490d69b67089c3dc8b290f821f2c62b8cc915aa281c6348fd5238a40ec1358f951a8a05a452e85731f6a02fc05c8e3719aa2c645978cbb1f0e36cc02487af1e5a38247a685350ca23d826f7c0ff2165467e5ee8cc915aa327492f87cb256e3c6c54e8a070f724acc7768e3b0de21be47099249227a45ac8ad89fb1fa229bc7778ef5138e315c634919b1f62445c75587c31d361bd47808b290f822d5c53a90451dc23b9c886919f1bde393c1b289d506723b1c4ee8dbd13ee46d473d92ad14d62c848238b371d6a3f5c90d8b1d16663d646b291d70f5e3f1c04781171f32482c80b8f6314ce41648298e371d722c645e58bcd1a2a2cbc15e83d7002a32ec8598ef701fa010c7c34f59a4be315c63487cb19924adc78d87b923363ec488b87b7153a3aac3e18e9b0dea3c0437886f915aa281c53a8bdd249244f48b592b31eb235542b68a5c9eb32f2c88883cb1fa9467e5ee86f90de2497c3e58cc9256e3c6c3dc919b0f6e3a2c37a8c5718d2383494292b324922a7475587c31d363c043e08e1315aa281c741919f25423d6486890911cf2197c6c286571e5e248c921911d0a4214746e8928b1e32152467c8d3d1a7229742cf859d20b643247e791b51f5e457420590c0a33f29d464e81bb193a06a40d591b31d561f0c95b925f0f963a6c37a8f011652332456a8f1b153a281c3dc92b31dda38ec37886f91c26492489e916b22b627ec7e88a6f1dde3bd48228ee11dce44345ee89c718ae31a48cd8fb1222e38343db92850ae615b44918a5d14d2467c8238dd11d6a417c90d8d11209a3ed47eb8e37163e45d475c9275235545d65e5911107a23f528cfccc915aa3c6c54e8a070f724acc7769249227a45ac8ad89fb1fa229bc8228ee11dce29a48238eb5243641343e1821f04563a0c3e58f01165238ec7778ef5221a2f744e387c116ae36fc32b91d721221ebc8b49191011e467c7cc8923241634444fb8fb51cf638dc5328cfd20b22d3c8f1917513aa0c0408c8eff2256357480d51759652332456a8a9d140e3bb471d87b9249244f48b5915b13f63f445378eef1dea41147708ee7221a29a48238eb5243641347eb8b23252245d292fc5750f6d327666487baa56f4adc3da856d0f6d4ade66487bb1e224adc0e08f310ae61eda95bd2b70ae61eda95bca75256e1f2c66487bb193a497c6b191891e223cc43db922f0f7215b452e8ad5153a49240a389d5124636843ba86f91c26281c9598f8f1d6a486c8af8e3913f63f44537922b22d6271c4ee89f71cf629ac8188ee11dce413471d8eef1dea2c8c7178fd718ae31a47358fb1222e38343e681b91b7e05140a48eab16ae1f0c7d38bdd1f6a38dc67e8b4f23c633648eb87af233e023c8388b2925223d446aa8dbd21ed4a467c78eb5243633f46ef924122063cd476f9013252133663e58cc915aa2a743dc924925663e3c75a921b1f6a38dc58f915f1c7227ec7e88a6f13ee39ec53590311dc23b9c8268e3b1dde3bd45918e2f1fae315c3e08cd904de2a748af8e390f724acc4fd8fd114de27dc73d8a6b20623b847738e3b1dde3bd492489231f1e3ad490d8b231c5e41345ab87c31f6a38dc67e901b1a66021482f80bf2416026c6a090171b06409a7d3d2b70f96332456a925f1e2248bc54e87bb193a281c0a389d51b421dd437c8e1322be38e43dc92b313f63f4453791891e621edc915916b138e27744fb8e7b14d640c47708ee71c763bbc77a924912463e3c75a921b164638bc8268c5718d239ac70687cd037236fc6b1814502923aac5ab87c3044e09ac6a28fa722060de482f8fef1b4e482c05f856d202e026c6a08a5d1ec63ed489f8e37209633f47385189a4be)))) (q (q (q (ReplayFast.packedGroup 6 0xd9c8038f291cce04d26c5c7b31d7e362c8f58d5b1bc61f0471a916b24cd362e29d8e6b0dea3f942ad8d8a9b3b3e4487d5057a0a638da76fcca924a13ab63dc8cc70a923ab26d9d29f1dda29b481e913d221a40bc82f8e451c9a27ec7e88a69220a40ac7178de5203a45a45a081fb167d3f0e3e6921b20f63a147e14def9d521ddc824d1c723b5456e6fe917f1c6e449a662c9ed253e331293fcf351bc9471e2c390a4a29b453486a50798f663aa48a690789e0b14ec7485081a1c634648404f899e6a3e626d7c7b909f6169486c51d5a3aa1f0a7f6cf4f1fd94a4638287031b59359e19287c31e761eca7c2cf9f0dca3e143e051eda25a3d3c05c50ff811e4b0487f83af23da34647e5929b24053cee79d87c11ace4a449518ea921fe1bf46d78f890f8a3c143e687a51e263ecc8e38d8524513e2679d87c11ace4a449518f890f6e356c6d7912d1e9e45168bc917d2432456279dcd6725224a8c92e4f059ace4a447828d431e7645e49518ea921fe451493f8df8a5231edc2b687b4a15f445c7d84f119e2242ba955d2ab215d35c66b890ae9947328c9484cc99992456a82ed05d20913b2e6518eca9a4f328c693507d9e2242ba64ecc9d215d3cee6648f3a9e4f3c9c8574fe39fc642ba78dccc91e3532ee82e8cba9bab328c6ea4d4d99463532859ccc9216545ce8578cc922e53b8e6648ee2a16333248585063a0c642ba8aad155215d3d0e7a190aea17b42f48575101994644026f2cca31bc9482690490ae9fd73fac8575015994640526aacca31aa93a8e6648ea2a44b328c9124daf9b5e42ba7c6d05d1f19495e65192569c1b41747064e37994638da8d4cca323513bae6518eeaa07740ec8574f39a0ba3ce2795cf2b215d4ae695c90aea0c341848574f0399923c0a8a7d14f215d4abe66492ae9bef37dc8574fb39f6642ba6f1cde3215d47368e690aea3ef47dc8574f3199923cc2809cca32025445e82e9116a50f328c943504b9946412a7fecffd215d3fb67f690ae9e1b3c348574f0599923c12757ccc91d5d447e0d490aea0f70694857519f829242ba780c145215d4a1607e90ae9a6f03cc857518d838242ba90dc197215d44b607f90ae9ebf06f48574ce5835642ba7adc1b9215d340666490b29c7f332485850ab999242aa854ccc921513afe0a390ae9da32f2c80e4d678aea1eda783cf070f5d33de8a48ef5238e1f028f2cf8521c61f048a491c69f13332485790ff1f121f340d291e49f1333248578f8919ee3d3c3e28ef50f82452487f814722d63c3c7718f0a99ef3e2494b92a30f6e15b43da4d7599923aba7c4c5750f6d3dae85787b5032e3daa64dcc9b0f6535fe1b787ca9aef0db43e5504186ee1f2a84bc3790f954a6e12e87ca9fb30e3c3e54eab87161f2a79bc2f70f9545ae18087ca9f97098c3e54ef584de1f2a6ecc2fd0f9532e683f8cb89c0b38143da51eda1fe47b2953d2a70f69480e90187b4a4d7377c93552619f9a4982960d25325813e9614d8fa4a27335bc89c4ddd9952377281cd05d20723762808d05d202140be651902f1de93bbe6518eef1de93b766518edd1de9376682e8dd91f95446688c916aa27b44f48b5502b994640aa6e7cca31b9d37f66518dfc9a5b328c6964e6b8f56497a929c19d215d4006651900124a636aa799c7c50f4a45c27f0c7c50c4e3dfc7f04e499f9a1de287dd0af0f7206941da80d721f5476666491d92165375e7548dd6a323464472487b2a3233324857919121561ecc8bc8f331cd63aa47888f371e263a4475592650f6a3f6494d87aea32342bc8c887b5032e1ecc3dc86fd1d523c4470590971d5649943c187cb21c6410417f87c122fa35dc8ee8d7f0d023e247014d779aee35d467b4e49a15e3aa4724819d077e43fc3da91a30f72359c6b48ed09c931bf47848f131c923a4479287b50f5e3afc71f877e9d7f33243da90ab0d321e843e58ebf06d64a6e04c90e3253648c271fd26523a135666548d589bdb0ad485f4eb59f4629d475a4d679ace358c6f687b6a32315b43db50938f96424c6a187cb04ba3fe46758cf11d32464479f50939b4e0a6c1319092a03b328c80e52c182424b0287cd0af22921f040ce862121f21ebc0478e3f212234048bc87b323a23c4a71fccc9256e3abc76a91791e4a3c4a64acc950f95417682e8c56a24f377c8934fa586ea3e927dfc7b31a863efc8288df899731f0c5aa8cb89dcf4adc52e4ee1994642bc8af8e3914da41147708ee7209a38fc8b589c713ba40f47778ef51c5e2ca43e08bdf1db627dc73d8a6520b2414c71b8cfd163e36c49078b11209644fc7b1901724163e647ad82ab19ca33bc4849101124603fc7af912c9d6b328c7768a6d208a3b84773915f13f63f4453490471d6a486c826903d1dba3bd47178e3f22d6271c4ee89f71cf6299482c90531c6e33f458f8db1241e4a4c825918d1a6d37b63dc85a11bd9328e6648ad4a15f33243dd4ee58f963b94857523b9d063aa410286fb2475402e83f9274a2473894891900a9fcf3a3c3398fe7251540ae8158ee6a21b393471c8a6d208a40c453b8a691f463f444e3910c9c9743fc72550e7804e009487350358a42428a82ec5750f6d45be8bc916f20a13ba63dc8cd71dd143fe0cc8cc90f753ede7db87b69ab733246ad87baa43f32a490f4ecd850e3b326b8c75d1e2135ae3e287a51ac6) (ReplayFast.packedGroup 6 0x3e54896917d1db63b9c5ef921b0f72492489e87b325662a74503925318d2248c6c589d524ba45cc8598f5b07a247647018f470f862d541198221251e0d6c91d8dd51c1942ce90d8a9d140e1ecc3dc92b31b162754924913d1c9a27ec7e887c51dce29a48238d2d1f46271c4ee8fb51c6e2c7c8868dcf209a3bb471d8a6f1dde38bc93987cd1db644b45ef925318d23ec488b9051216645646da835d0982355493a8fdd1c2949ce90d87b324a635d4932925d0f8249cc6978fe71c161e943e28f4f1f2a434c1ea83d3246242ca705d1552436494c3d98d7524ca1ee492e87c124e634bc7f38b290ab6281c4918d8b1d1a382c79386f90dfa38ac3e187330e6244d46f491ef0f8a47742d087b6a3df455464a925d0f82362c7a78f95044e45f43db83d507a60b54745905123de13dc792914aa3bb1ee43ab8e0b23ba474c54e9249227a27546ba919b221a373c9598e8d0df2384c7c78d2d209a1bf45ab8eed1c7639344fd8fd114de3bbc717902724ca31a45ee92291d1241ac8748fdd19ae461c8cc92931ba2460458e905f1c522ccc6868b4120a6407482e8e37243943a63dc8e0b0df21d5c76290e9236e13f48dd8ea5249a351c713870b0e76136486351dd8cda19cc74791dd0a3a465a7f3c7b90eae350c89687c50f4a48a43ca8fe69a5f49cc92987b31aea499490d87b90eae49743e08d8b1ac2358c6b68d731ade34bc3d287791e4e430c6a1912d206a437473b92291da64aa43c987952486147c28e8e1b1b6e13dc2058f1ca187494c3d98d7524ca486c3dc8757204e49749398d6d1ade34bc3d28f271d1a1de439387c10ab6362c75691812186104c20591bf2466433c845924d0f261e548748d9f1e3a14d46db51bfa4a61ecc6ba926524361ee43ab902724ba1f046c5855b24e635b43938d6f1a5e1e943bc8e8d1e4e3ab48c090c30816104c6b985e10f6e168474591bf0e76431c3868f1d236e4352861ce9b24ba42148618e83250234041ec8364a50349743e087b90eae45e43db87b90b423a2c8df91591b36175c79285210a3636dc95892809d5b1f047a7903b22fa4212697c7c10f8a44b47a78f95243245f41e98d2f210949ce93987b69fdb089c8f78feca4e7455492987b31aea49949398f951d02486c3dc8757204e49743e08f4f24323464869912d18d238f488b8b29153a281c9598eed1c76362c4ea9249227a39344fd8fd114de3bbc8cd910d1b9e38bc6188fa31d5a16847c789c71a5a27748de8bdf1ffa41fc8c890df234633ac65c8fed19e63fbc05f8cb514ea38947da83871c6e44c467e82bf067a334c6128b11192132e61138cb8a3472f7c7018e9919730d346128a751caa3ed471b8cb8a32346448d191571d2e1f0a7fed15524a6486c3d98d7524ca1ee43ab902724ba49cc3e08f4f24323e5474091bd0b42434c6ec912d22fa34642ad8d8b1b7e35b46b790851d063ff491b8e0319e633ac7f78da7017e452c7bb809b1c4a3c941c2837f22b244a4890917920a235f48918ccd19420d9466f831d1ba546f63dc85a11d5a1d5c81d87a50ef247fc8de92591ada35bc68f5273a4a61ecc6ba926524361ee43ab925d0f821f143d287791e4e1edc75685a124b249cc91c873b1b3247fc8de867b0e1a35b46b98d6f2172430c349840b25693afe74192831fdb3fb43e251558ae61eda6bad25f109641f27e1d13920f93c4692f87a51e221f347e690411f8549166ec83232489477e6ec92449b17362c93292a324be477c3d990611aea486c8aa87b91d7e1f343ab87769d7f3afc7a7912d19d245ac7d64ce9a4be1ecc83091d90f863aa46744d75a3be3afc6ba51df8f66362c6bb92a324ca1f148aa8ebf1bc645ac92f906120fa3afc3d287cd1e361ee48ef91c5234d45566c592a324ca45ac6bb816702ca469e92f90611cd63afc3d287cd234e1ebc02591551dee1f0c7548ce89def3bdc66191a4a34f497c8308ca919d1362e75f8d8b24a6469c5ee8a0724361ee43d992b31dda38ec924913d153a31a48f587c1165245ac94b9267215a339c7e58f8524de350c05b80b5016602bc491890920be391468e8ca9243e38447f88d6125262974799907f14da38343db8eef1a9634448858a7513f6396c7da904514d238dc6e790471b6234b467e4d1da436494c8b590ad19ce31a43d791551a3a1ebc8aa81190f72492489e8e451862281c3d992b31dda38ec54e87b714ea352c6888edd13f6396c4fb856d09d613bc5378e7b14ba42d4789904514d63ed466087c31b9e411c71b8e9522c2329c7178d2d1d8e36ac6d391271e7149be90d90b324de1ebc66585730f6d49be3e087c524361ee43d9926f1952103c8d083cd0f9a1e9481490cf1e4e421433686730b824942665d0b3011e012c8aa80c1199634746599123079a3a5427584ef23293e166c592530f66469c3e291eb0f8245ac8568e8124ce486c3dc87ab1c6a14ec37a917b1f0a3904313906f219e350c744906b23e24a848e18e911abe46cc3d787b7011e012c8aa8ccf0182136c87a90d708b6479a6c5cebf1b163abc3e24d8b9d7e362c771916b252e469c92e90ab2162499c85687c1016e38648fa87cd079a49bc3d79299245947d678587a51d0647d47988fcd0ef138666c5925d0f823afc8559297016602d48b592672162469c7718f0f1c323c2c3e64e19a2d642b482083cd1c32)) (q (ReplayFast.packedGroup 6 0x3f5482f8df5208229d490581172001385e89e8fa3138e27744fb8e7b14ca29d482c4df5a4a644143d58d7124ca1ecc8308f2b1fca1ebc3e192450ed2466c90d8a9d140e1ee49598eed1c76362c4ea9249227a39344fd8fd114de3bbc7d189c713ba27dc73d8a6b2062373c717915512463e3c696904d1fae489459487c1011e3e745ee911b18d249cc7d891170f9a333c6fa851921d6385c7ee8cc71ba24a4c83f905f1fb6343482b4df58f66490c88e8df50f86281c9598eed1c762754924913d1c9a27ec7e88a6f1dde3e8c4e389dd13ee39ec53590311b9e38bc7c78d2d21e613ec282926908163a7c7d7908d1d6a3edc71b905f1f0535c66b8856d14b935c692991050f66350c830921b0f7237bc3e18f2b1fca1ebc7d18d711ba23efc9228a072566362c4ea924922aa248c82f920b202e3d8c5ab8a9d1dda38ec89e8e4d13f63f445378eef138e27744fb8e7b14d640c46e78e2f1f1e34b48268fd7244a2ca43e08f9d17ba446c93987cd1a1a414c71b8cfd169e478c75a8bcb179a41fc33a928b14ea34f489f905b2096404c7de8b4b1d6d3ad675a8f511f8e454a7dfd21b0f7249248aa892320be2a7450387b325663bb471d8d8b13aa44f472689fb1fa229bc77789c713ba27dc73d8a6b2062373c7178f8f1a5a494c88287ab20c23cac7f287af244a2ca47ce8bdd1862446c63492731f62445c3e68d7f1aee05a48888a5d1bca34347e38f3520a638dc6f55225a2aa023c92987b320c2486c3dc8ef524ba41cc93281651a8641f46ee90489e573e745ee9253220a1eac88d87b320c249cc3e6921b0f724acc54e8a0722aa248c6c589d522f220dc7958ef524ba36e48b192651afe059c0b2816920fa44447db8ddd14ba1edc53a914d20923e8c9128fbf1a860f34839904e9e573e745ee9253220a1eac63492731f62445c3e6921b153a281c3d987b92566362c4ea924922aa248c7958d6920fe1edc7d18f8f1a5a29d464f4f2b9b1645544919253243649cc3e68c691f62445c8828f9d17ba3cac6a18b290f82446c3d987b9140e27547ee921f229e364488e8b570f6e1ee494585350a722a749598eed1c76492489e8e4d13f63f445378eef1f463ba47c78dd11a7636a47618d2d20be167c69e8a5d1a1a3eec82d910d20a6442c58e901f1b9e38dc599904b209a2d3c7de90551fae344a795cb290f821ecc29a853922f21eac88d8a9d140e1ee49598eed1c762754924913d1c9a27ec7e88a6f1dde3cac3db8a751f4641147c789c71b9e34b44ee8e2f209a3f5c8058e890d2e2f3464f90e123523ed48f98e371ece3f6c2818fbaa1c315b452e4c9fa27a271c4ee89f71cf63bb471d8e4d13f63f445378eef208a373c717904d1fae2ca43e09293193e3f6c82f8e3724164382805c7b92566492489e89c713ba27dc73d8a9d1dda39344fd8fd114de41146e7904d1c763bbc7178ee91ba2417c90590171ec6299c82c90531c6e2c7c69d8d69201534ee3dc8fdd251636a469d90a49f3b494c882911b0f561ecc83092730f9a486c54e8a070f724acc7768e3b1b162754924913d1c9a27ec7e88a6f1dde45544918ee70d5244345348dcf1c5e3e743e08b29256e1edc53a8fa31dd2411c4e38dd11a5a277482f904d1f6a482c7eb8e37202e33f47b18b4f227e412c7de8b4b1cca3adc82a901325263b7c694928aa56f494c3d99061220a1eac7ce87c122aa1aa48e291ed1d3e1a7c81d912d256e486c3dc8fe521c63e7c75690891b1a3aac11387c31b224a946f04d8d8f6636343ad8de11f853aae8aa87b3220a1aa48e291ed1d3e41843d58f9d0d3e40ec8718f9f21121f0490d87b91b163aac6bf87b722b239d42e88fdd1b221f0c14891af25753aae8aa87b3220a1aa48e291ed1d3e41843d58f9d0d3e40ec8718f9f21121f047a7912d256e49cc3e6921b0f72362c7558c950f6e45647928e75229617446d38fdd1a8a36443e14eaba4a644143d5915520761a7c35487b320c23e748718f9f1fca47148f68e9f225a3d3c05f92730f9a486c3dc8d8b24ca0594755907d1ae237bc7e690490f8637d46a291af21b61edc65591591eea369c28c90051eca37046bd8ecca1c7486c3dc92530f6641846da8fe50f8245548e291ed1d3e44b47a780bf24e61f34871928924ca35fc0b2907d1bde1d6c82487c320d237d41138d45235e369c65590da9f3b455489692730f9a1ecc7ce8db922c608bc8b751058f66418493987cd22aa1f148968f4f220a1f047ce87af1e0a3a448bc8db9045e4abc1b15105a4362a7450387b30f724acc7768e3b1b162754924913d1c9a27ec7e88a6f1dde1f14773910d1b9e38bc53491551e9e44b4929906118d249cc7d891170f9a248c85992651afe059c83e8d711f6e47b405f875b20be391468691051bfa414c71b8e591c1a33bc7ce8db903be458c8b7c7af22de3a42677cb1f209a3f5c3e28edb17be2ca493a8fdb1b522c446dd8cef1eea369c66d8f469cb3486c54e87b9249244f45038d8b13aa1f14773910d1b9e1ecc9598e451c9a27ec7e88a69220a34346fe904d20a638dc67e8b4f22aa3d3c896917d1dda38ec5378eef1c5e49cc3e68edb17be494c8308c691f62445c38d8f050f6e29d43d78fa324d23e749058e751652405c9568f63163236c489f8b2f20963962859c7c522aa49cc3e687b71f4629d47a7921921a6) (ReplayFast.packedGroup 6 0x1ee4924913d140e362c4ea906124be466c8868dcf2566455449186f10df2384c7c78d2d209a1edc70b90531c6e33f45a791e31dda38ec72689fb1fa229bc7778e2f1fae499479392730f9a32548f48d6f1ae635b463486f51c1a37745948dbf1ac635847d891171d5a2f74893901b220643546548f351d32379286aca070f664acc7768e3b249244f472689fb1fa229bc777919b221a373c71786f10df2384c7c78d2d0dfa449c8818b57209a33f45a791e31fae2ca43e08ed321aa3a24835918722762f343499085081e3a6653a8ca2a277492489e8a07221a373c8268cfd169e2c7c3d992b31dda38ec72689fb1fa229bc7778e2f1fae1bd46f28eb922763cd429a91829ab31ebc25f8d589fdb486c54e8a070f661ee49598eed1c76362c4ea9249227a39344fd8fd114de3bbc929906124be466c8868dcf1c5e45543db8e1724e61f349328c950de21be47098f8f0dfa2d5c3e18c690dea38348f48dbf0f8a2f7c7f6912d1e9e3b6c7ca808522e63a6480e91d9017e0ac48cf8d409bbb1ecc9298ddd20c2497c932925c9bbb47a490d87b90f66494c92e926502ce059492f907d1bba453491291130f5d47a63d9921b0f724acc5038d8b13aa492492991e924be1edc7d18f8f2336385c6fe8a9d20a638dc58f913d221a373c8268eed1c7639344fd8fd114de3bbc71792651d1a31a49398fb1222e1f3492e87c11a421f145ef90b3225a3d3c76d86f51bf645f493a8dbb1bee36a2690d25323d2497c932915524ba2ca43e092730f9a348453a8e8124362a743dc9249227a281c6c589d5233644346e787b32566248c3db8fa31f1e385c6fe904d20a638dc67e8b4f1dda38ec72689fb1fa229bc7778e2f1fae3c9c7468c691f6e2f748968f4f2076434c8be8df71ba2417c90590171ec644fc8258fbd1696399476f8eb71c1a1bd429d8f0520de0d748ac87af24fa20e47928e75011e3cfc6678d9b21ae37148444edf940e1ecc95989d51f4649246e8905f2416405c7b1913f209641548098b1316224a4c95685cf0bb63b7c6d48e751c02416c8ac83f31a7a14e429a91b525163a247914df7a4a6497c9328f2724361ee43d98df70eba335c37c90eb1d16146c28b84f69f6f494c8f4925f24ca455492e8b290f8249cc3e68ed914ea1ecc90d87b92566281c6c589d5124649243db8fa31f1e466c70b8dfd153a414c71b8b1f19fa3bb471d913d1c9a27ec7e88a6f1dde44346e78e2f209a3f5c7938c951d1a31a47d891171f6e02547e58ff31c1a36546e891f31bee1d7466b907f0df243ac75c8ea49b2b2ca43e08b4f1fae466c959924920be482c80b8f63227e412c7de920f16962f2c5e6907f1cca3adc337867520aa404c76f92ad1c02416c1f98d3d1b5a4a2c6ca868f201e1a4c8424ff3a4a647a492f926522aa362c4ea892318d2486c3dc8a9d24e6466c3e68c950f6e3e8c924913d140e44346e787b325663e3c70b8dfd209a414c71b8cfd163e348453a8ed924ba1f045948fb71f963fcc6ec8e811e4e156c7468fb1222e1bd429d8f0520de189c1ae8df71ba239445e58bcd1db641fc904867f1abe331c2a492a11a02453c6c88fe1223a490c89c8e931f42435c2ce8ea109ce3ebc8438e749ca3492489e8a07221a373c8268cfd169e1ecc959905f2416405c7b1913f20963ef45a58e651db22c7c7768e3b1c9a27ec7e88a6f1dde38bc90791151ca2415480992ad1f8e37847658ee49f6f2d3c3d992b3249244f44e389dd13ee281c7768e3b1c9a27ec7e88a6f1dde44346e78e2f1f62445c3e68fb72222417c90590171ec644fc8258fbd241e3e345a591150dea14ec7828e651ca2415480992ad1e6a378492b8da69a431ecc90d87b92566281c6c589d522aa248c924925323d2497c3db8fa31f1e466c70b8dfd153a414c71b8b1f227a44346e7904d1dda38ec72689fb1fa229bc7778e2f24ca49cc3e68c691a423f547ca8ff9215a1f047db87c517ba452482f920b202e3d8c53a913f20963e348bd862706a23f348678ef3217547a63db91e90ada29728f4d1e91ae2486c54e8a070f661ee49598eed1c76362c4ea9249227a39344fd8fd114de3bbc7d189c713ba27dc73d8a6b2062373c717915512463e3c696904d1fae494c88287ab20c23cac7f287af244a1f046da8f9d17ba446c63492731f62445c3e68e1720a638dc58f92751d723f746f08e1520d239d48ac917d1f964a6c7db927f203547a66b891050f6641847958fe50f5e48943e092730f9a486c3dc91551b162f2c5e68ddf20fe444433c868d0d2219fc34b8675198e3fc42a48d7f1faa3f2c9458e15223a490c74091e9243234e47d092692112435c73a859d22b935c690d8a9d140e1ecc3dc92b31dda38ec6c589d5249244f472689fb1fa229bc7778fa3138e27744fb8e7b14d640c46e78e2f1f1e34b48268fd724a644143d590611e563f943d792251f3a2f7463492731f62445c3e68d431ae2466c70b90531c6e3ad46c88de1198e41fc75c4eb5a4362a743d987b92566281c6c589d522aa248c9248fa31f1e34b4776913d1c9a27ec7e88a6f138e27744fb8e7b14d640c46e7904d1ae2466c70b90531c6e33f45a792651a8638ec7778e2f1fae494c88287ab20c23cac7f287af244a2ca43e08f9d17ba30c488d8c6924e63ec488b87cd0f862d5c9228eb520fe44448f191f31fe2))) (q (q (ReplayFast.packedGroup 6 0x2a7c49d91031c2e36ca709d1e514ba362c4ea925322aa346c3d787b30de21be4709915f011e3b5408b81211cde462c536903d14ea41148178a0713f63f445349047205638bc830925f0eda3cc437a8e9b24aa42a489687c51e4a38fc8bc8f1316ae1f0c5ee8d43208631a44918ec722a60ecc1d88f170f722a748e087b7221e49248cc8cd7255234b470b9091220641348298e830c3a18a482f8b4d1c6e0da490591e319fa3e7c80a91bb1c8e383268dd25524a645546c5840f0f664744654926d1a361f146d18e3f1e1a45e470790a31fe23a6c83091131e6248a46c28e8f21221f3474187b722b23e7c7ae90ac9b47362c8aa925324aa1ecc8e88d1b17ba1f14654925d140e479452e8a75124627546d191790a7214d46f190a3238a3fc48898e6d20fe420c71187b71f4639243d2911b0f9a3fac78d8dd1235139267248f309c4746cc830851724be3cc43b68e229b4746cc6c5915524a649543d991d11a361f14654840f23ca429c7488da319f64184911925f1e6213dc3b68f9f0db641a485692611aa63a047a983c51cda1f3486b8dff011e427a68dc7b3081e3d3c757921922f23a4491184f6a3cb15b43db4d199e6e346485691e52292346c3e1916506d13c3e3e290811b56452479b8f0f1e1543361d19152a4ab49743e04cf199e202f2683d2a3215a494c3e28f0d1fee0d3c8a98d07074649543d290cca4a729d49298dd70f6d494e9298d6d24be47b43e2911b23d237743e091d71cd6486c54e87b30f724acc5038d8b13aa4554491924920fa1d6c8ef90b71c263e3c696913d138e277483b8b291b7e358c63492731f62445c3e68fb51c6e3bbc6c7929b1e793bbe7c78d2d1dda44f472689fb1fa229bc4e389dd13ee39ec53590311b9e413467e8b4f1c763bbc7178fd71a663cd46f2910119463ef48844f3da4a635b492f91ed0f8a446c735921b153a1ecc3dc92b3140e362c4ea924920fa1d6c8f48ddd0f82477c85b8e131f1e34b483b8dbf18d249cc7d891170f9a3cf484b8d8e9baf15b452e4d8fa4822a7450387b30f724acc7768e3b249244f472689fb1fa229bc7778e13138e27744fb8e7b14d640c46e78e2f1f6a355471b8d8f096e375c80d4f3da4e61f348f48dbf2482486c54e8a070f661ee49598eed1c76362c4ea9249227a39344fd8fd114de3bbc9298d6d20fa1d6c6ee87c123be42dc70989c713ba27dc73d8a6b2062373c71791ed0f8a39ac6188f8f1a5a41dc5948c691f62445c7fc8f3d02d229747da8d551c6e363c6de84b71bae37aa8f6d21b153a1ecc3dc92b3140e362c4ea924924a635b483e875b23d237743e091df216e384c7c78d2d14ea47b490d8a9d140e1ecc3dc8d8b13aa492489e8ee724e61f348aa8f4f225a494c6b6907d0eb647a46ee87c123be42dc70989c713ba41dc92f8c691f6a38dc6b08e0d1e0a1ebc79f8e9d1f1239626b0ccfd140e1ecc9598eed1c76492489e8e4d13f63f445378eef1dce44346e78e2f1db644b43ad87c1216e384c5948dbf1ac635846b28ee11b624ab46d68ea522a2481c79a8e9d1e7d42de37084c1216d3a766df8e431d3a1f0c7418ea923a947b690d8a9d0f72492489e8a071b162754773910d1b9e1ecc9598e4d13f63f4453492730f9a3b6c8aa8f4f225a41dc9298d6d24be477c6ee87c123d236fc6b1892323ae446c35491730f5e47146f78f3f23da1f0c5ab8049044e3514881905f1bca1edc53a8d0d1e6a3e8c8238dfd1b4e02847755077a4a635b492f91df1bba1f048f48dbf1ac649cc3e6921b153a281c3d987b925663bb471d8d8b13aa492489e8e4d13f63f445378eef22aa248c5ee8bdf1dce44b47a786a923ae446c8868a69238a37bc8b987af1b9e47b405f87c316ae38bc0218049044e3514881905f0f6e29d46868fa3208e37f4829920b209a38dc80b8cfd1ec644fc8258fbd1ef641dc7c34d6d9bba1f048f492651ada35bc8cd8bdd17be44b47a792191d59466e90d8a9d1b1627548aa8923140e1ee492487b32566466c3db8e1720a638dc6ee87c123d235cc6b78d59011e3e8c7c78dfd1ada156c9328b291b7e494c63492731f62445c3e6923d225a3d3c76d8f9521a647b490c80bf14ea35447568e831c063a741e88d332296414468780291ca148f68f48d6f24a61c9c6b98d6d23be37743e0927324361ee43d98c690f8a48f49228e0d223614ec3728f7f22f641bc31390cf1b6a34c4744914d2522357c78a523d8f821ecc754923d0c42476c744906b244149163d98ddd0f82486c54e87b9249244f45038d8b13aa466c8868dcf25661edc7d18f8f1c2e37f48298e371dda38ec72689fb1fa229bc7778e2f23d235cc6b78d5924e61f349328c950ab636fc3e19127248a47e48a987b71f46486c3dc924922aa248c8f48d63153a281c3d992b31dda38ec6c589d5227a39344fd8fd114de3bbc8cd910d1b9e38bc7c78e171bfa414c71b91272206417c905904d19fa2d3c5ab91e30f863f5c53a9014a3bf37743e091e91b7e49cc3e6921b153a281c3d987b925663bb471d8d8b13aa492489e8e4d13f63f445378eef24a631a474d86f520c21bc437c86fd1c1a497c70987c324ca466c2ad87b71ada35cc6b78f8f192a443470b8d2d1b9e414c7178e371ab2477c7f68d43231a44b48488bdd1d06449c1b291f91d8d3fb67f687b324a61bf45ab921b153a) (ReplayFast.packedGroup 6 0x49dc8678fcb21ae19cc3368e9b1e821ebc65491ad1ab23d542e08fc09e83494c8e890832366346c8f28f411e261f0c73492a721353a6e74d8df8a4671f34919915524a647448418d1b23ca49546c59159081e104c2058e9f0f5e023c9608f6f1e2a497467890f31bf349e46fc50f3a4a647948e88d1b1bf243cc75491e70f861ee47b590ff1f9133c694d8cf11ff149768f292531daa32f48aa925d0f9a1f1468d876f23fe3e6c93b8fd51ff23cdc8a490f91b563c2c3e1924b1a86439278ad155011e346c8f2925524a63c5474d876f1aae3aa428e87c321b2392c7b590ff21263f24848929b20ca33c47a14d57a4a647948e88d1b214e355c8f387d10f7234d47b590ff1e7642941e087c30516424a78ad25323a237e478a8d5721e53dbe7b790f1230137c672d87cd0f8a479492a92531b161b9431387a7246637c43d7808f1daa1ecc792853b22b2104c2058fe324da1bd48798d43223a1c7c6ab8f6d0fa137c692a92531b161ecc8e88df09cb71ecc83d8a9d14ea479452e87b91b1627547d1915f249244f44e389dd13fa396c53490471a5a40c46e7904d210646cc68d925524a647449598a071f6a38dc67e8b4f19c649747f58d8923164a548ea91db16ae433464a83c51faa3fdc7fa4c95a0f62a7453a91e514ba1ee46c589d522be492489e89c713ba27f472d8a69208e34b48188dcf209a3ed471b8cfd169e478c68d832522aa49745948ed918624acc64a8bdd0f8a49549298923078239a47e48fef2206054c6588cad1daa417c90590171ec644fc8258fbd1696449482a91431be6408c5f28e5f22822cfc78b81fd22a637647fb83cd06d1415654e87b92566492482f920b202e3d8c89f904b20aa404c9498e33243e00a476750cd9a360c948aa925d16523b6464a91e514ba29d492989231b1627543d7808f25823b5465e90cca3b7346c192915524ba2ca476c8a7523ca29746c589d522be492489e89c713ba27f472d8a69208e34b48188dcf209a33f45a792b324a6474464a87c524aa248c31086fd1e263aa48ed8f091f6613f495e914f238a41a465e91991d661ebc96090cda2a643347639286a3ab1ee43e287c30c421bf47898ea923b63c247d985390a6a475428184fd229e34ec83492a9233232dc77d87d0a50f0f046188a0717ba39a478b8fc922062d2479a8e6520264a1c8a08b2f168a398c6f9902317ca397c5ab8205194a3c4a72fcbdd0f8a397c5f190671bb6404481c8fb11fa6474c81b8be099c7494c8e88c9521061f1468d91e524aa362c29d8ce3247e1ebc3e1808f25823b5465e8feb1fc63de48668d431f9241b471a4df18a76338a818d249227a40c48868a6d14124acc6f84ff5992a43341d28cbd1fe949ae2059158a317479452e903d14ea41ec54e8edd1b1627547d1915f0f724acc8c58a6d208a373c7179249227a271c4ee89fd1cb629a48238d2d209a3f5c8aa92550f8a4974594925323a22f7468d89231f6a38dc67e8b1f169e49ac82f920b202e3d8c89f904b1f7a483c5a58bcb179a39941e886751faa42b46518f9f081e487c7d99158a4d7440c6e883a524d6449c2db83c11d7e0c9483a4d1ba3ca297481e8a7524a645546c589d518d2346c3d7808f1daa39b43d98a07022e048470990af0f8a2f748b687b71f46457c71c8a6d208a40bc724907b2086454c3dc8a9d20c21bd437e929f2492373c79887c316ae385c7c78e2f07920f1c78b8ed11c1939267d1915f1c7229b481e902f236631a43e68e3d1aea1e948e991171e6239240bf86f90dea1bf43dc8a9d24b239bc61887c316ae49246e78dc71caa385c7c78e2f1b563c5c80e50afa3ca494c68d87af011e3b5479291450f6d410e8aa92531c92479468d87af011e3b547928c690f6e45143e28bdd20861e948575145a4aa494c6c5912d1e9e45147575043a2aa494c8f28d1b0f5e1ecc92e8b29011e3b5408b812122a6392488d87ab14ba281c6c589d51c2641ec3dc9249227a44343db8fa312464acc7c7902b1c2e37f48268a9d20a638dc67e8b4f207a29d476e8e2f1fae410c7f591b31e4a428c8ed921321e63aa46f18b571ea2402c8f18dbf1945428e68d87af23ca494c8aa808f1daa045c09092550f66454c92e8e492236297481e8a751c2641ec54e8edd140e362c4ea87b9249244f488687b71f464acc7c7902b1c5e385c6fe91b32086362479290a31e262d5c92150a38f563e8c3dc8a7524a645544918d8b13aa45e428a8de32146471c8058d731939490e50389d50f72492489e910d20561ecc9598f1324863c5c3e14e139a361ebc8f2925322aa023c76a8121022e3c9450387b314ba40f492a8a751b16275471f90a922f234dc942912d1e261f145ee87c316ae3c0470991cf242639243d2911b0f9a325476391530f6e372494f831d1e2e4a747d18eed22be29b44fd90451fa240bc5349047205638bc92183b3217e43f40f68cd103e64a9c3e78fcb03a2010c05e8c93211d490e3d98df92486447450389d50f722a7492484fb24d2385c2058faf2039384e9298e3f24aa45548f28d1b0f5e1ecc854912d0f8a3c040478ed50242045c8b68f2522f23c4c5ab8bdd250a34dc6a18a071cda410c6348a5d1246362c4ea8e9b20c21be437a925f1e6248a47378c311c261f3471e8d1923a619cc6b591171b563b4c72a851d0f6e391c0c381850772)) (q (ReplayFast.packedGroup 6 0x47147f287af1d0a3c448dc8f911b4e484c7928d789a13495493292a30f6632747e68d750f9a497c8308d771afe494c8aa8d0923921f0c6f78ea920f2350c6ff90ab22f240fc7f28dc70f5e36ac716929b212e44ac05f834f242d47266848a5d1b1627548aa892324aa35fc8e491191c9a281c71c8a6d207a44348178a750f664acc4fd8fd114d2411c8158e2f2492417c6868dfd209a3f5c72289dd24ca4a8c6ba87cd24be418464e8d7724a63b646f78ea9246a41e46a18b4d1bfe42ac7819179207e381454e8fb51fca371c91390e51c6e1ebc6d5804d19fa054c7e38b291692390c88090131cca446c7de8eb69db3342452e9155124649546bf91c92232362c4ea8a07221a29d472687b3256627ec7e88a69208e40ac924905f1a1a37f48268e3914da40f48178e2f1c8a27749518c6924ca35d47d891170f9a3b6492f906124a62d5c71890a9215645cc7818ce522f2467c3db8a9d1f6a3f947d18e370f5e482c67e8b1f011e405c5a78f6323c644fc8258fbd19aa3e1c65d4cd5808633540604e3196ae29746c589d522aa248c88c8e4d140e38e4536903d221a40bc53a87b3256627ec7e88a69208e40ac717924920be34346fe904d1fae4954951926524be41847188d750f9a32746348d771afe494c6a18d37250a44b48e69049238a1f145ee8e0d1952493c3d78b29223e3c043db8fa3241645fc71b8ca3153a3a147888daa9947413467e8b4f23c6328c775511f9b1627548aa89232232492482f8e4513ba1ecc95992552546499492f90611c6235d43e68a071afe29d49298e3f1e36447c54e8fb50f6e38dc7d18d271dde4902684ca5d1b1627548aa892324aa35fc8e491191c9a281c71c8a6d207a44348178a750f664acc4fd8fd114d2411c8158e2f2492417c6868dfd209a3f5c72289dd254631a49328d751f62445c3e6925f20c235dc9298d091a163cd48558eaf1e36350c8e68bdd153a3ed43db8def186238dc7d187c316ae33f49058b4f23c6400279aca5d1b1627548aa892324aa35fc8e491191c9a281c71c8a6d207a44348178a750f664acc4fd8fd114d2411c8158e2f2492417c6868dfd209a3f5c93292a3193a1d6c6348d751f62445c7e687cd24be41846bb925322f2467c7808fe50f5e023c3db8fa32416405c8bf8f631c6e44fc67e8b1f169e3cd4672907b1ebe2a748258fbd1696399478b87c31e263aa490284c121ca01343e08b291a9a3adc88d92c29e2f2d3c7de8b4b1cca497c3d990611fca1ebc3e6832b18d23ec488b8ed91e2e0c7487e8b57197732ec7bd90631cd6445476d8bdf204943f63d98f1321de481428390e521fa010c9234f35940e472488c924920be1ecc9598d0d1c9a27ec7e88a69208e37f4905917f1c6e33f4685910d2056413471c8a6d207a40bc717925f20c231a485492b9237247346f78da70f862d5c79a8f1722023ef465d52558f6e494c92a914523a21eca92ac7c524aa45649298e5b1e1a42a471f835d255638d28acd1590f5e362c8aa925323ca396c71f92191daa3c947368cbd22f2346c74d91e121023a7c67880bd195a492c6d38fa51e261f0a925d24b1e261f0a74dcd8b24a649548f28e5b1c7e486476a8f250f6645643d78d1b22f23a6c9608e6d210632f43e28f0d22923f2c94d8d070f9a33dc7858e4b0f85341e92990a9016a4a6c7e591490f5e346c71f917923ca3b547928e9b1e024b047368cbd1a6e341c7fa8ec71fb20da48ca83c11f723f22785c7b90f8a3c2c68c85a10eae36ac86c8daf1d8a372427e92b120d249aa8accd8b24a649548f28e5b1c7e486476a8f250f6645e43e28f0d1a36103c65491e122b23f2c94d86e10db633243e68cf70f863d14725ce4b240533263d992531c7e45e48f28cc9214e3b0480487b921f6480a90cd2531cb638fc8bc90a924aa362c04780b30f5e4864207915923a21eca72dc7b31cb648cc8f292531cda023c3d78ca91bfe49547b88f251e0e1f0c2078d1b1b16350c78491591f3e1b6c6738fef1c961ee48c18fe4a46747949298e5b238a39b272dc7c51a3649549298e5b0f9a48cc8bc90ab1bc6457c93c8d6725061ee47859199229d457e8f28a5d1b1627547d1915f2366420c72d87cd1be248cc8bc87b3140e38e4536903d14ea411481787c524a6378c61891d31c7a2f7468d925522aa248c68c87a51ad6471495e9229197a19cc73c87af25823c3c662916d13f63f445349047205638bc77e8f6b21fe3cec0c0817d07821f0c5ab8a9f12760a2c78b8fc91a5a385c8818cf1209a414c80e801d169a38dc72a8e0123c62c7c80891011d4d3bf63dc8efd0eae145c28a8ed30efd48ce3d98e5b0f9a1f143d2925323a237c472d87cd23661f1468d92551b1648cc7418621250649dc83291e524a645546c592552366396c6f891d12466346c3e2928324ee023c76a8cbd258218843e188430c52187474187cd2106350c7af9229228e3c3c7be8d170cf64564925829b21ce102c67890f3254e1be43dc91bb1df941968aa808f0f86494c8e88d1b24aa362c8328f4122b23a7c8be80c11f9632b48728cff1f913d0692a86e10db648647e58f40a4ef1f1442186291d061f343d7840f195245647cf86e10bd649dc1b48d59213a360488991711d1e3a2478f5233a4a6474472d87cd210646cc3e28d1b24aa48cc7cf84e50dc21b6c7fd921919ce) (q (ReplayFast.packedGroup 5 0x4954951926524be494c3d98c9d20c239ac7488ca922f242ac78d8d4320921ee2735d25524ca4a8c3d98d7518d239ac7068d8b13aa342475e913d1c9a281c71c8e3b193a3f346708cdd1aee35fc53a92530f5e42a46a18d37250a44b45ee87b71f46271c4ee89fd1fa229bc822902f1bfa455477a8dcb1b7245e47808f5f1f8e3e649058ef11cf629ac823902b1c5e4acc3dc8a9f1f8a405c7b18a6720b2414c71b901b21de36746c852b39b1627546848ebd227a39345038e391f46271c4ee89fd1fa229bc71d8a75208a40bc7788e7b14d6411c8158e2f24aa4a8c932925f0f6641849598def0ada297470b915a9b7339ac3d790a90f6e37f48aa8db922c6350c92a92a324ca497c3d9906124a638fc78d90bd0f7237bc3e14dfd8f6e3e8c50387b31a123af46c589d51bfa3c6c3dc8a9d25663e3c6964dfd940e362c4ea8d091d7a44f472687af21521edc7d189c713ba27f47e892851a6e495493292a30f6632747e68d751aee29d47808f5f1f8e3e649058ef11cf629ac8238dfd20b215b452e8a64a2ab1ebc854912d17ba4a1469b8d4324aa499495187b31aea31a47358e0d1b1627546848ebd227a39345038e391c7632747e6925f20c235dc53a8fa3138e27744fe8fd114de41148179155153e2a749598def20f63c6c7c78f01205615b47e38e2f224e29747cc8e371c2e482c8bf51559b1627546848ebd227a39345038e391f46271c4ee89fd1fa229bc71d8a75208a40bc3e091550f5e42a48968bdd250a34dc92a926525461ecc6ba8c691cd638347d89117193a3f3492f90611bbe338466e8dc31aee35fc4918dcf1c5e46c43dc907b1e3645e47808fc71f32482c8268ef1214238dc829905914ce3d8c80b9019193642dc6e8504da09a3f5c3d9901b1d723c4c8778da51ce93f1e7e391691d8e37b28d8c9d51d7a44f47268a071c723e8c4e389dd13fa3f445378e3b208a40bc6e78e2f225a2f746a187b31aea31a4706925f20c2377c9598def1f1e1f0c5ab91b1203a375c70b50a9a4aa499495187b31aea31a47358e0d1f62445c92f9061193a281c6848ddf1d7a338466e8d7f14ea494c6c589d5215242ac78191f722f21ee454e87b7256636d47d18f8f1a5a41cc76e8bdd17be3d3c3548def233a1f0a76ed13d1c9a281c71c8e3b153a3b743d987b9256627ec7e88a6f208a373c7178fa3138e27748bc856d14ba3ed46aa8e371b0e378480d5073a2aa3bd48394e6ba4aa4a8c93287b31a12494c73591cd0f8a42ac7a782a706be380a684cd090ada1eda684d2552546499492f8d771afe494c3d98d75193a41843e68fcd1a121ee4751907b1e361f1495c8fab22f2) (ReplayFast.packedGroup 0 0xf6e15b43da87b70aea495493292a324be1f346ba87b2a4bf)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000010000000120002000000000100020000000000000140100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000010000000120002000000000100020000000000000140100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000010000000120002000000000100020000000000000140100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 54, 56, 113, 128, 169, 185, 188, 220, 253] 0x2000000010000000120002000000000100020000000000000140100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2702e03c04005006)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12b8a6)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc357f2fc)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11a62d26e)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1318b2)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12581a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12fe5827a)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1422741081d)) (.fork (leaf 0x18e29c47887) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf8dea25a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xd159b244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x126e46274)) (leaf 0x3e83e07a8f21c83505a074)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb7d68236)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe3dc024e)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x13be70280)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 33 7 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 39 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x12223c0880f)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xf45e13c0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xca58d240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11fe3846e)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb255d2b8)) (.fork (leaf 0x1762744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x109e0c264)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdedb624c)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15a2744888d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x12f8ae)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd5da4246)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13c8c8)) (leaf 0x1f23dc748b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbd5732e4)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11462126a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x145e84286)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x11221404805)) (.fork (leaf 0xfe1ec3583b) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xf1ddc256)) (leaf 0x1d2344648c5))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xc6d8630a)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11de34270)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023f47c8f5)) (.fork (leaf 0x13a25442815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x107607262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xdc5b1360)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13e84c)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xa213424845)) (.fork (leaf 0x1922a448889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfadee3da)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x123896)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x128e4a492)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x11c888)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x111e1c268)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xe6dc6250)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14167b284)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 34 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 15 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x7a0d40e815)) (.fork (leaf 0x3105209411822042804) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x12d8aa)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xcdd94242)) (leaf 0x1722a452829)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13a844)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb4d622c2)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10c611266)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe0dba24c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x137e6827e)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1722a44c889)) (.fork (leaf 0x15e23c4580f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xd85a9248)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x12d653278)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc057923a)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x116e2626c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xecdd2254)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14585a)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [82, 92, 20] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 38 6 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 44 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf0dda256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc4581300)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x10915d) (leaf 0x11c63126e)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a2334648c5)) (.fork (leaf 0x13a25449885) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105e04262)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xdb5af35c)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19224444885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12e82c)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd259d338)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219431825) (leaf 0x127e48276)) (leaf 0x1161f5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb956b2d4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x10fe18268)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe55c3250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13ee764ea)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 12 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 34 2 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 2 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3205c0a813)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf55e33c4)) (leaf 0x1181cb))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x121812)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x121e3c272)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x11a884)) (.fork (leaf 0x1762744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e264)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xdfdb824c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13f8ce)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce38c33863)) (.fork (leaf 0x19a2b446885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xff5f725e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12c651278)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe57523a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11562326a)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x148689288)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 4 1 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 43 4 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xb21240c809)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xf35df258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x120810)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11ee3646a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb0559232)) (.fork (leaf 0x1722644a819) (leaf 0x18c711620))) (.fork (.fork (leaf 0xb215429815) (leaf 0x108e0a264)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xdd5b3364)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x13365f4bc)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x19a32c2684b)) (.fork (leaf 0x15626c4788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfc5f125c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0xd4da2246)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x129e4c496)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbbd702de)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11361f26a)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe7dc838e)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x143856)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 31 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 37 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 34 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xc216410819)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca13422805) (leaf 0xf7de825a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x122814)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x124e42482)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb6d662ca)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x10d613266)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe1dbc24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x139e6c280)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822e450899)) (.fork (leaf 0x340580a012223044010) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x102dfe260)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd95ab248)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13d84a)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x11e88c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x118e2a26c)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xee5d5254)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14ce9228a)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 33 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xfe1f43d85b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf05d9256)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xc3d802fe)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x105603262)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdadae24a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13065927a)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x15229c14827)) (.fork (leaf 0x19222443885) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf95eb25a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd1d9c336)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b846)) (leaf 0x10f1f5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb85692d0)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc216424819) (leaf 0x134838)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x128820)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13de744e6)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 12 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(prev h 40 4 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x15e23c1780f)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf4de23c2)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xcb58f240)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x120e3a272)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb355f2bc)) (.fork (leaf 0x1762744d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10a60d264)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdf5b724c)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x134e624c2)) (leaf 0x2023fc7d8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x15a27446885) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xfe5f525e)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd65a5246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12be50278)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11d80a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x114e2226a)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea5cd252)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x144858)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 19 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 10 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x6a0940a805)) (.fork (leaf 0x102a03) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf25dd3b8)) (leaf 0x1d234464849))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc7d8830e)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x11e635270)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x119802)) (.fork (leaf 0x10e195) (leaf 0x15787e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1328b4)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xdcdb2362)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x132e5e27c)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xe21a428849)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfbdf025c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd45a1246)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12964b494)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xbb56f238)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1358ba)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe75c738c)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14267d284)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 34 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 3 2 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 41 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13225c0c817)) (.fork (leaf 0x3105209411021441004) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf75e725a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xced96242)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x124641274)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb5d642c6)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10ce12266)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x140850)) (leaf 0x1fe3dc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1da3345688d)) (.fork (leaf 0x1a22444788d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x101dfc260)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xd8daa248)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12de54278)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc157b2f4)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x117e2826c)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xed5d3254)) (leaf 0x1151c5)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14be9028a)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 33 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 1 5 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 44 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x10a20c02803)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820fc1e831) (leaf 0xf15db256)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xc5d84306)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1388c0)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x106e06262)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdbdb035e)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13165b27a)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1922a444885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfa5ed25c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xd2d9e33a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x128649490)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xba56d2d8)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf216424819) (leaf 0x110e1a268)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xe5dc4386)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x142854)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x420740c815)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xccd92242)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc216428821) (leaf 0x122e3e272)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xb4561234)) (.fork (leaf 0x17627c4d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1338b6)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe05b924c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x136e6627e)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19231444885)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1005f925e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12ce52278)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbf57723a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1368bc)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x12a8a4)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14968b288)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 38 4 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x11e22c0780b)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x156ea654a))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf3de03be)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc958b240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11f63746c)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb155b2b4)) (.fork (leaf 0x1b22844c819) (leaf 0x158900))) (.fork (.fork (leaf 0xba15429815) (leaf 0x10960b264)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12689c)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x133e604be)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2744688b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfcdf225c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xd55a3246)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12a64d498)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbc5712e0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x113e2026a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1298a2)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x144e82286)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 42 4 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x18e23c44887) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xf85e925a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xd0599244)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x125e44274)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x11b886)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe2dbe24e)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13ae6e280)) (leaf 0x1fe37c5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1722dc548a7)) (.fork (leaf 0x1a626c4a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd9dac248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12f65727a)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc257d23c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1378be)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1468dc)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x670ae13c24045086)) (.fork (leaf 0xfe1f43d86b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xefdd8256)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xc3d8023c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1a626c49883) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x104e02262)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12589a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12fe584ae)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1c628c31823)) (.fork (leaf 0x15222443885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf8dea3d2)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd1d9c244)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x126e4648a)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb8569236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10e615428)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13be704de)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 33 7 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 26 7 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf4de2258)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xcad8e240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x139842)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb2d5e2ba)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x109e0c416)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb636a)) (leaf 0x3703e0600b916c2d04c038)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1b634c2d853)) (.fork (leaf 0x19a2b44888d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfddf425e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12b64f278)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbdd742e6)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x114621440)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x146685286)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 13 3 (by decide))⟩,(low h 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 2 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x9a11406805)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf1ddc3b6)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc758730c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11de34466)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10760740c)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdcdb224a)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13e8cc)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x19231c24847)) (.fork (leaf 0x1922a44c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd3da0246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12964b276)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbad6e238)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13583a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe75c7250)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 34 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 3 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x13a2540e815)) (.fork (leaf 0x3105209411821441004) (leaf 0x14b866))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf6de625a)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xce595242)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13a8c4)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xb55632c4)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10c611420)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13866927e)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d232454889)) (.fork (leaf 0x19e2bc4780f) (leaf 0x153876))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1015fb260)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd85a9350)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12d6534a4)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc0d7a2f2)) (leaf 0x3403005089e13826048020)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11762726c)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xecdd23a2)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1458da)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 38 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 11 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 4 6 (by decide))⟩,(low h 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0xfa1ec3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf0dda3b2)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc4d82302)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x138840)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c2364688c9)) (.fork (leaf 0x13a2644a885) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605262)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xdbdb024a)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a4b2)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x16e2cc1b833)) (.fork (leaf 0x15226444885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x12e8ac)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd2d9e244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x128649276)) (leaf 0x1181f5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb9d6c2d6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x110619268)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 18 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 36 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [25, 27, 89, 91] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1a624c29813)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x14a864))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf5de4258)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x121892)) (leaf 0x1722a4538a5)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x12263d272)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xb3d60234)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xdfdb836e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13666527e)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d638c35863)) (.fork (leaf 0x15a2344280d) (leaf 0x152874))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xffdf825e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xd75a7248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c6514a0)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbed7623a)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x115623444)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x12a824)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x148e8a288)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [83, 82, 92] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 4 2 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 43 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1322240c809)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xf3de0258)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x120890)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f637270)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1722844c819) (leaf 0x158880))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x108e0a412)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12681c)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x133e6027c)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xc21742884d)) (.fork (leaf 0x19626c4788b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xfc5f13e0)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd4da2342)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12a64d276)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xbc571238)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11361f43c)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x129822)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1438d6)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 37 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 10 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x14226410819)) (.fork (leaf 0x12e23c44887) (leaf 0x14c868))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf7de83ce)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x122894)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x125643274)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11b806)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10d613424)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13a66d280)) (leaf 0x1fe3bc6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622b4548a5)) (.fork (leaf 0x1a625c4a893) (leaf 0x154878))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1035ff260)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd95ab354)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13d8ca)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc1d7c23c)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13783e)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xee5d53a8)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14d69328a)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 39 4 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x790da1ac35061092)) (.fork (leaf 0xfe1f43d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf05d93b0)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xc458123c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x11be3026e)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x13a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x105603404)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af24a)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1306594b0)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xe21a418829)) (.fork (leaf 0x1922a444887) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf95eb3d4)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xd259d244)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13b8c6)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xb8d6a2d2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10f617268)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1288a0)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13e6754e8)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 34 1 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 27 2 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 40 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x19e23c2780f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf55e3258)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xcbd90240)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12163b272)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11a804)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10a60d418)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xdf5b736c)) (leaf 0x1171b9)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13f84e)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1ca38c32863)) (.fork (leaf 0x19a27446885) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfedf625e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12be5049e)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11d88a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x114e22442)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeadce252)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1448d8)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 35 3 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x11e21c07807)) (.fork (leaf 0x1fa1f43d875) (leaf 0x148860))) (.fork (.fork (leaf 0x820f418821) (leaf 0x12c828)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc8589310)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11ee36270)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x119882)) (.fork (leaf 0x117195) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215429845) (leaf 0x108609264)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdd5b324a)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13365f27c)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf21a42c849)) (.fork (leaf 0x13623c4688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfbdf03de)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xd45a1340)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x129e4c276)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbbd70238)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x112e1e26a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe7dc8250)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x10a175) (leaf 0x142e7e284)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 10 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 3 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 41 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x16e25c1b817)) (.fork (leaf 0x3105208c11021441004) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf75e73cc)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xcf597242)) (leaf 0x1722c454829)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x124e42274)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb65652c8)) (leaf 0x11719b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10ce12422)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x1408d0)) (leaf 0x1fe3dc5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1422744c895)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1025fd260)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xd8daa352)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12de544a6)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11e80c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11862926c)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xeddd4254)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14c69128a)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 20 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 92, 20] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 12 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(prev h 11 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x3205404805)) (.fork (leaf 0xfe1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf15db3b4)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc6585308)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11d633270)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc708df)) (.fork (leaf 0x1aa2744a885) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x106e0640a)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdc5b124a)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13165b4b4)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x15222442809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfadee25c)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x123816)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128e4a276)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11c808)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11161b268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1428d4)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 36 7 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1322540c815)) (.fork (leaf 0x14621441803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12d82a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcd593242)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x12363f272)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb45612c0)) (.fork (leaf 0x17626c4981b) (leaf 0x63e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x10be10266)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x13766727e)) (leaf 0x1fe3ec6f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13a25446885)) (.fork (leaf 0x15a2744680d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x130830)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xd7da834e)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12ce524a2)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xbfd7823a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11662526c)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xec5d1254)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x149e8c288)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 32 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 26 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 11 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0xba1340e80d)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf45e1258)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc9d8c240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11fe38270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17627c4e89b) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10960b414)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xde5b524c)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13466127c)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a24446885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12f82e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd55a3344)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13c848)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xbcd722e2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x113e2043e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe8dca252)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x145683286)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 37 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x820f41081d)) (.fork (leaf 0x18e23c43883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x109145) (leaf 0xf85e93d0)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xd0d9a244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x126645274)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb7567236)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10de14426)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe35bf24e)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x13b66f280)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1822e4588a9)) (.fork (leaf 0x1a625449883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x131832)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd9dac356)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12f6574ac)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc2d7e23c)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x119e2c26e)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12b826)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14f69728c)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 39 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 36 3 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e471389c7138a264c4ca8981130625d44af8e3d11fe24444908931128224e449d80d909721f9a71ec9831302271c4e288f711f2036c25d87e69c6f38e471b89c29c7326d46ff89b69c6f38dc7188e35136226cc4cd899d1c72250c4b18cb5132638ee4c0883d130532d665a89789c7326744cd8939106624ea71ace311c6a2522718ce311c4e24ca718ce311972248a718ce2d1c62244a71bce291c6d38b67148e2d120138a67148e2b11d938a67148e331c4a235c46c88cf11a2230445688a7102222a271bce371c5a38c471a8e271972266465a8979132e260c4c089011226248c499894912c6250c4a28939127624c4490891111fe23dc47c80dd097a1f9a65ace351c5238ac7168e311972389c6ab8cb51c5e251c46b896111da25ec480895d1226250c49189329c6b38d471389349c6b38d465c89249c6b38c471a89149c6338b471889049c5b38b471588ee9c5b38a471688dc9c5338cc71488c29c6722ec6fc88bc9c5f38bc4b44e379c6e389c65c8e351c6238ac716897d12fe25a46ab8961196a251c49a8925122a241447788db1c5f233c40d88d0996b25a449c882f1275355e4b4894f106a254271bce371c6238d47138cb91c5638a44b28967129e25446ab88ef120a24544928935128e252449c89331246244c48088ed196a230c46b80a5119d32d645d8cb51179355e7168e2911b6237446888c31aae22f271bce371c4e32e471a8e311c5638b47148e251296253449c8935124a2454481890511ee23bc46d88dd119e231400d88a7115938c67158e3111e138ae4728dfb11cd38de7138e37126d389e4948e05125538de65c8e37124d32e648c8dfd123538de71a8e37122d38d671a8e31120e242447b88f111ca32e44734e379c6e38d44854e379c6e389c47a4e379c6e38ac4714e379c6e38bc4664e379c6e38cc45c4e37995a32ac4524e359c4e38c44794e279c56389c4704e2b9c5e38ac4654e2f9c6638bc45b4e33995632a44514e319c4e38b446f4e279c56389c4644e2b9c5e38ac45a4e2f9952329c4504e2d9c4e38a44634e279c56389c4594e2b994e329444f4e299c4e38944584e27994a328c44e4e259946328444d4e219c4231a2711cc671c431fec6324e159c2a2cba70fce151659387670a8b2a9c3738545944e199c2a2c9a70bcb251c2b1fc45914e13801221ac0054e11801221a40054e0f8012219c0054e0d800a218c0034e0b800a21840034e09800a217c0034e078012210c0054e05800a20ac0034e038002209c0014e01800220940014dff8002208c0014dfd800220840014dfb800220740014df98002205c0014df78ffa1fcc4054df58ff61fc44044df38fe61ff44034df18fe21fec4024def8e12002a6f6c707001537ae377800a9bd31bb40054de78dd6002a6f2c6e90015378e373800a9bc31b940054ddf8dc6002a6eec6df0015376e36e800a9bb31b6c0054dd78db2002a6eac00b0dae00226e9c00b0daa00226e8c00b0da600226e7c00b0da200226e6c00b0d9e00226e5c697000d372634a80069b8f1a4c0034dc58d22001a6e1c66f000d370633680069b7f19ac0034dbd8cd2001a6ddc667000d36e633280069b6f19840034db58cbe001a6d9c65d000d36c632d80069b5f19640034dad800e195c0024dab800e19540024da9800e194c0024da7800e19440024da5800e193c0024da3800e19340024da18c72000a6cfc6370005367631a80029b3718cc0014d998c62000a6cbc62f000536562b880029b2715bc0014d918ada000a6c7c50500153636281800a9b1714040054d8989fe002a6c3c4fd0015361627d800a9b0713e40054d8189ee002a6bfc4d9000535f626b80029af713540014d7989a6000a6bbc485000d35d624180069ae712040034d7188fe001a6b7c47d000d35b623d80069ad711dc0014d6988ea000a6b3c00308e600026b2c00308e200026b1c45b0005358622c80029abf115c0014d5d8882000a6adc43f0005356621e80029aaf10ec0014d55871600226a9c389001135461c380089a9f0e140044d4d870600226a5c381001135261bf80089a8f0df40044d4586f600226a1c379001135061af80089a7f0d740044d3d86b6002269dc359001134e61ab80089a6f0d540044d3586a60022699c351001134c61a680089a5f0d2c0044d2d86920022695c009068e002a694c009068a002a693c0090686002a692c0090682002a691c2e70009348617280049a3f0b8c0024d1d85c2001268dc2df0009346616e80049a2f0b6c0024d1585b20012689c2d70009344616a80049a1f0ab40024d0d85560012685c2a90009342615380049a0f0a940024d0585460012681c2a10009340614e800499ff0a6c0024cfd8532001267dc297000933e614a800499ef0014149800699eb0014148800699e70014147800699e30014146800699df0014145800699db0014144800699d709bc0004ce982ce0002673c165000133960b1800099c705840004ce1822e002266fc11500113376089800899b704440044cd9821e002266bc10d00113356077800099a701cc0024cd180e20012667c06f000933360368004999701ac0024cc980d20012663c067000933160328004998701840004cc180be000265fc05d000132f60278000997701340004cb98096000265bc049000132d60188000996700bc0004cb1805a) (q (ReplayFast.packedGroup 6 0x39127fac7ff05920ff27f9c44b08613fc659885ef16653fbe0bc8e709fdb01640468f829fd73e0c7f4c08d0fc93f9e3f3807b018a039a7f2c3c1077a352c6998df49fc70f3c1e4879c9fc319143604fdf8fee099c409826c9fbb16f40bc87ec9fb70e641cd8ec50ac53f667b184ca9faf06843f54fd582123f4e7e28efd1f433e8404d80b69fa31fe431e86a10d893f3e3f580791d6d3f3606180c91be13f2e099812d1be93e867cb80b510523e827e4c7eb02f206827e3c20b0b7e1fb27e2c09300ee02f27e1c7ef040608827e0c5f70bfe3db27dfc67b0d0637ca7dec7ef020607cc10f4fbb8fbe1c443cb4fb981a63c3c6f84fb78ff21b146dc86c09f6b171c2e0812d030e07227d9c12f026220027d8c7e701c620b40724faf8fca10e443684329f5b098c3fb4fab85921ffa7d4c13b1be93e9e26787e69f4b1ffc04d80931be20f1c16083fc9f4701dc7d0c0871be13e7e19d87f89f3b09943fb4f9b8ea60f8c3ff4f9981d61f9a67cccf91f1d331e6638df09f2f02dc40780ba9f2b0fec3ff4f9383ca1fb27c8c7190fd13e3e3fb823704c53e363fb82771f1708b41314f898fee099442d82689f0f19f43398df29f0b1f9c265886f09913e0e07087e69f0337546e68f6e9eff080c0fc82050fda1df43e34f7d8efa16f43e887c69ef71fbc0b582249ef309143fa4f778fd21f9c7b58803098e35842b24f758e421c7c6fb4f738d821fe27b8c399073a394a7b7c7250e5637da7b6c49f094a200a76cc5191db13dae22e846110053da63f4846d1ecf1c642b14f658c8a19241de4f6389de13ac1114f618ff21b0444786c89ebf05cc2bb821e9ebb1f9423385e508613d6e0fd82229eb309e41de4f578fda12f42aa85b09eab3c6c1e14f538fd21c4c2bf85629ea31fe431d869d0d913d3e3478f4d85a21fd27a5c7e51026009c3f24f3d9e7a2f7a7a4cf3d17b93cee79d8c369e8f3cf45f04f459e7a2f8a7a1cf3b18713d063f38f3f894e132279ecbd91c162f6a79dcc331c2230d279cc20303813cde3f48395073637d42b28e111a0315246804f2b84063caa77ccef917ed3cd677c8bf49e673be45fc4f319df22fea797cc07062e3022796cc53075e3152795c3dd03813ca639d8f2783361faa792c7e7098a13246db8d6f1be53c8e27784e701793c867058df09e3f383c1a74f1d9a4637c278dc3a7073e37d278cc5b50fd93c5e70483c7053d3c563f485630ad637b46804f138fd60f240cd4f1184961fd2787c4a901ae1fb2786c7e709ce1322784c7010e0a3c243fa4f0b878a211c1e04f0984f23c1e12487f49e0b19043604f038fd2158c2b58ded0e2e37da780c7f5048e21541254eff857e0ad46f84efd85760ac46f84efb8fd605e47384ef997e238345f94ef7879e1faa77ac203044d3bce3f78109043d3bc60bc87ec9ddf0e641314eed8e321e5a6cac7c70f8a3654775cda1100534062a08df6998b33147728d0106693ba669f8df49dcf00fc22787e49dcb32d419a8d0b1a2237c2771c71b073a1fda770cd491a9e0f0a76fc33b10b632d276ec3c310ba0efa76dc69b1be53b662908df69daf02043f34ed58dea1be46fb4ed38a8615346fb4ed18ff21a6c3634ecf8c920a1c3fc4ecd860a1b04765c6410fed3b26040819a9d8f0bf417c87e71d8b11b43fb4ec387920f3c3cf4ec18d861fe275fc50f0a1237da75ec68d0d161a1405a80450fe93aee7088df49d730ae41578df09d6f067c3f54eb5993e32ba701ce0317653ace7018bb09d63380c5d74eaf9c062eb2756ce031755391e7238a6c9d57391c5354ea99c8e29a2753ce4714cd3a967238a649d47391c5314e379c6e27f271ece3d13cd3a8671e89e49d3f38f44f14e9d9c7a278274dce3d13bd38e671c89c09d3338e44df4e979c7226f274ace3913753a4e71c89b89c6b38d44d74e919c6a26b2718ce3113213a3e718898e9c5b38b44ad4e8d9c5a2562725ce4b127d3a2e725893c9c4f389c4974e899c4e24b265cccb9123d3a1e65c891c9c5338a44874e459c8a23f2742ce4511f538ae71588ea9d0738ac4744e339c662302740ce33117d389671288ae9cff38944564e7d9942226273dc7fd0e8139e63f986249cef1fcc3054e758ffa1622739c7f1047939c60d187ea9cdf00ac3f24e6d83f2071a735c5170a3e37da734c7fb0ffe1cec1ea4e678fde07cc1114d03866a340c19c4e658136020415b80ba9cc71fb425387830b6139863f987e50fee08ec2f94e5f8e2a0dc472ec53b1cb714742948df69cb31fd4321864b0fee395e11682449cab1cec0cf4e538efa1e6a728c099006e02fa727c3a5075a37d2726c7eb0102067a701cba71c062ea2723ca5f1c02298265ac3370ff138d671889951c6a32d2718ce2d1c62391a71ace311c6a258a716ce4b1c5a2502718ce2d1c622512725c9391276392604187e7092202243f24e4792be25d44bb8d5712b138b67168e27126138b67168cb9124138b67148e2d122138a67228e2911fd391647b88f91c7f38fc3f3846f0fd138fe02d87e508d61fa271bce3d1c6e27a271ec9db1c0e277271bce371c6a38c44eb89c51c8638f44bc896112c6253c4a180a3127138f671c8e371c5238b465c8e311c4e275c72189d9138239044d689931c7a23fc4888e3f124224c44a24e43938e271441d89689c83271c4e2899b1082267271fce291c5a) (ReplayFast.packedGroup 6 0x40ac79d507f985241fa815cc27205542168429080a10f421c841502da05a427a850d0a1213942168428f30a10f421c799502da05a3be2850d0a11e6942168428beea10f421c5f6502da05a2faa850d0a117d142168428f44a10f421c7a3502da05a3cf2850d0a11e9142165e59084a10f2f24843502d978e40b2850cbc52141385e5878e16a11b423483b508fa11e4222848d091211542a685490a4a15742ac81850a3a1462b5c85350ad955e42b2723ce4720f13aae75590989d533aa484d4ea79d4e42ca752cea5216940be8178a4d1d453a6e4e48e9a9d27267c7494e299c52392a743ce871d1538a67148e269d0f3a1c7444e299c5232e2743ce87121a3a144698e829d033a0473e88aaa2cf0b1c8b2d0590fe9458e64c8c9b1d69407680e87ea9e6f0e3c79b4e5f8e16397a832c1af20c93b3617e8ecc9dcb3b943fc50db8732436a866c4532199403e236900ea00738248014feb88da3faa826c1eb2099458680f87eaa2bf166c3f74cc5998a1fe272cc6451cb145767248492a2b70fe43ff4e6f833e1faa7a5cf4b1cdd456670682e8a2af381403a51559bf601428a9ce13071945460f487eca29f078c3f6514d9c0e04628a5c1df0fd945262dc87ec9c0338042b951478ad21fa28a2c5650fd1450e2b387e8a28317843f74dff9bfe136a89fc5b10fd944f62d987eca27709a43fb513987f21ffa89bc4cb0fcd44d63bb87fea26716dc3f65131898e1f9a897c6c50ff144b636587f8a2571b1c3fc51299c1a1a62893ce070a0d449670886f0a247382c33851218c361fd288fcdff01e144760f087eca23718843fa4e0f9c1e1b8288cc4330fc9445e0ce87ea9bfb37f4031511584421fba889c2250fdd44461ff87fea21f087c3f7510d84461fba885c33d0ff144262b587e8a20f13243f35105898a1f9a881c4cd0fcd440621c87e4a1ff10dc3f24d039a061fe287ec0e50fcd43ee07387e6a1f303a43f350f784ce1fda87ac3350ff143ce704829ea1e309b43fb50ef84d61fda876c6c10ff143ae01487e4a1d300943f250e79bfa11e2872c61f0fe9438e30c87f4a1c318743fa504b8c2e1fd26f7cdef2095437e3f68d871b1216da86ecd2d1be9436e17c84209f631f9c1828fb0a1b309ec1de50d78c5a1fda86ac08521a700f405a50d18fee0994131827f1c85433e37d86f71bed4336773844d1f8a1f92865c093013637c2864ce090cc5431e3fa82cd1caf09e401e8e56a18b07e4861c77d0fd943066888d191fbd42fe0fc8e530fd942f63ff90bb87ba416a825cde5209542e63fc82f9216f09ec19a4e339c662352817d02f14e542d68178a74a16740bc53b50b1958a2b22857cac5159542b65628ac6a1572bb457850a995da2bca853caed15dd40c68188b00a14b40c458150a3a0622bfa816d02d17a542868168bd0a13f2ff4600509d97fa2ffa815d02b185d40a68148c3ea04f409c6235023a04631ba810d02118ed40968128c88a13740bc53c5099a05e29ea84bcac5159942565628acea1272b14568509195da2bd2847caed15ed42365768af8a11740c45825089a0622c1a843d02d17a942168168bd6a1072ff4601508197fa301283fd02b186141f68148c40a0f7409c6245079a05e29f283bd031161141d68128c8a9c7b38f44fc5073a04631c2838d02118f141be71e89fa9c6f38dc50a506d8a9e15146fb506b823604846fa506984f60cfa833cd0f1a0e02ea832c7ed013606dc831cfcd03c941867679048a0bf41644468fff20a94176084810b0ff2222c7c390458ff21f3c8224dbd8fd6023c75b4db99b7236f43e2505b87fa1ffa82cc68905961fe282bc7eb1c9a02040d480baa0ab0fe43ff4feb8fce38fc2348feaa0a73924093819aa0a337946fb504f811637c2826c1f90449412e6c38df6a0931fe40848334a08f129c78c50458d361b12821cdef1bed41066b98f18a07f1fa428684651c7140f67898cdb1d6d40ee2e485b6a073332c6f850378942129c6f95035886a1f927c6ce3f08ca11b47c687e4a0673e3c3f24e918a223c9a71ac3390ff139fe3fb82f11c4b3f7c721c24d04a6200271cc5630fd138ae3f485410ad1391627584ef043d3f9e3f38fe701ce39060668df09c5f38bc4b84e379c6e38f671e8e411c5a392c7138cb91c5239147158e3311aa233c71c89d3138a3a34053894e9c8339047188e3913a6390c4b84e419c72275474c89d31c8226a2717ce2f1aae3a344b94e2f9c5e38cc46a8e2b1c8a38a465c8e271c96355c4aa4e339c66389473e8897112a39fc453880d115138e671c8e351d1e260c4c08e91133620f44ce502f8fd229c42be8a6ea06340c43f6902f0fde2bf40fe8afaa0632bf42e78afaa05f2bf47e38afaa05b2f347048bcea05730ac7078c2ca05330f47ff8c3aa04f310c7098c44a04b321c3bf8c84a04731ac81187ff1dee31b2811cc6b0e7631b2810cc731f3631d280fc179033d40763e38fdd033d406e6fa8f1b06ca0efa80cc19b0fd5405e3a787c6a02b2cc42f38b32a0272d145a386070bf6200a808c097013220027afcf5f0aee1fba807c7e71c7e11a47c1807f0fc940360f387eca01733446f850098fd6066c73883d302fa37c2803cdf9100540161e08d330779400e048829ea00327fc2918a009fff0dc41ba87ff0e061fd27fec4310fc93fee7cd87c69ff30b0c3ff4ff79c56))) (q (q (ReplayFast.packedGroup 6 0xc3c1898df0a413179486b52079db61d3c3e252058ff2190434290eca4073b9c46852018fee43dc7d6822923e547fe293853aa3fb1df43ce51fb8cea19fc81b51f98cea47128fbc17f02f244fa8fac17f02f23c628f9c099012e390c86551f18fce37cc81b84891f4d47be862879ca3db1fe43428fe0a3d70ea41d08df4a3d302ec40c80bca3cf1e9c89551e5a06e1fb46f9817909463e4a8f1c4ab094637ca8f0cea71511477e598822f1665477604287e4a3b7371c6f951d98b021fa28ebc7e71f9a43ea8eac22b1e3d474e0b68226a3a339b40e28cb319aa20028e7c5530aa237da8e6c27b05023dca8e5c22921e547263f38465238f122c88251c58ff23b6c8954f079e0e34147bc51c3946241b451751c18fea09e47bc51bf815a3c9a8decc551c9e314a8ddca01026a27fa76dc69f1db546e6050809f1be146de09c8fa89edf381c7b751b59a7637d28d9d10520a638e28ccd1471c5646628d8c983019626026c1cdb71be635c46b991269a8307146a081c89f173e2c3fb4d859b0a360c89951af9f9607028d6c7e90e1a15248a14ce199c23ba28d5cf150fd946a61b083671be9456e7ff915aa34f301c8cb8c08a34b31547b78c529ecf11a47b351a18a8244ca7bacdf71eea46828d1c7190f4546863a687c6a32f1aa48cb519f9a1e07228cecc550e46314a8cdc2331e3d46662a48df6a32f1a9c6f951959a3637c28c9c315063220028c8cb5916aa45cc5b88b6d17122e1484c8e29a0f22efc5de91771c4e307c85a50238b7a1fb269ecd3d1be940d61f0905a9ab71fd422290e51ab640d2813c2cf0d1a1ffa74ecf651e870a143fa4ead9d5a2ee279dcb651705420e5b28b7ca13f2cdc5a54e17966e2d4279acf351c2d428e8518e16a15f2a6485750ad953242b2817d02f150940a68148a349e93286c51a4e87943628ea852c9f114093a6e4f88a0a9d273a4c74d5031a0624294845d08b1d0e3d2479acf35213b427484f90831e763d0c814d02920fb41f474e90271c5e408a826d04d0fdd38ce7198e289d1b38cc7464e2d9c6638b28bece3322f940c67199030a14b38cc852508b9c66422a743ce331d0d3d267198f489e6b38cc79a509d9c66427284fce33213d420e71990829e7738cc79d4f439c663d0a814ce33205141f6719907c9d3b38cc74e50279c66409a811ce3320453fde7198ff6a0e738cc8394e2f9c6638ba8c7c5d10e9546362e88628a3171abc2fa51898e5e189a8c3c72f0c1946163c48744a3070c841845181864208fa8bfc7870b1538c620a813e9c5b38b4718517d9c5a262a746ce8d22f93fde7fb8986a0e741cc4c34e299c52261a8bece29131938be7148e2e9c97392c6495075a0ea32428bdce4b1921388662d8e20a2f331647104ea398b63a8a744cc591d4541fe83f8c50a16b42d46285085a10a3a22859d0b31d1145de8428c12a2eb42cc6094e03971e380a84dcb8f213545ce5c6909aa2e32d745ba516f96b62dd28b6cb5d16ed385670a8b42a11b38545a05089a1122d02849d09321193be677c908c9e7b424c79e516b9df23cf28b4ca91155139f65498aaa9d072a445554e47948a391a83dca471c8d38de71b8a2c9d3338dc5154e8f9d1e3a62718ce3120f53fde7fb896c9c5338a44b650739c5241ca742cc95192d3a064538e80997322a47405071914e41c2745c8a920e140ae8158c4ea10f421c7454e89a10e3052713d087181d40b68168c0c9d1740b460850a1a142302a714ce2912a938b67148e2c9fef38a47fb5075990641d2725cc8120e9409663f90249c43318c7104ea398c23882711cc5f1c4541fe612907ea16b308c83f508597864212859cbc12109380e5d28e02a1372e8c7014eb397423aca84ccb9f1d653ac65ce8eb0a0f32e6c7584eaf97323aba853cb971d5d3ab65ca8eaca06340c45bf50a5a14a2d9a818d0a516c5422e8458b4ca14b422c5a44e879d0e2ce2845ce87166938565908e14a1132c7c70a4e1f963a387a83bcb1b1c3d387658c8e1c9c332c5c70e4e1b962a386a7a4cf491c31385e5888e189d0f3a1c70b4f499d0e2c4a846caeb21193cf6574908ca11f2b9c8474f4795ca423a848cae321213d165709090a1532b7c85450ab95ba42a279acf352155428e56c90aa9d0f3a1c8514f359d0e2b6a849cac321253be65609092a12b2afc84a4f33957a425284bcabb212d3cc655c9096a15f2adc85750b1956a42ba84ed09d216142b655890b09d0f3a1c856509d95663a1e7438a96a13f2a6c743ce871505420e7438a869c8f29747234eab94b63aaa840ca591d553aa652b8ea89d4b29547544ea794a63a9a79dcf3b1d4940be5278ea49d0f3a1c8174f3b94a23a1e7438a329e8728dc743ce87143140a650e8e879d0e280a83eca071d0f3a1c4f74e9d9d0e27ca750c9d11d413a7e4e78e9ea04f409c74e4e9b93963a72743ce871d35409e74389cc9d3326ac74c507b93523a6274bc9a71d2d3a564d28e96a047408c74a4e9393423a52743ce871d25408e4d18e879d0e2612717ce87131138b67168e2e9d1b3a347174e879d0e25aa839c96f1d0f3a1c4a94ff79d0e255a719ce331fed3ad664d8eb4a043327475a4e81912a3a02838c8971d01388671090709c47388c8104e219c4241ca711ce23204541fe83f907aa05740ac813507fa0fe41f2815d02b205141fe83f8f42a057) (ReplayFast.packedGroup 6 0x42c483c8a9d170a2a245b68ea716a628e45a38b450c0a470a769c715244a3b4c29e8802a4ef1fa438a870b03f243143f68fe321de4a9493b8fff0dee1c048888f15035611948ee8eb6a4ef1fa48628fe321de49dc3f280850a763b9c95180bca54b43140fc92a4a4ef07e43f687e9089a119429d910924ee3c5295fcfff0e024152950c7f9182e4a82942cbb71d9e2ed2907c7ef221a42fc3f79221241e44343fa82cd0fd24a047c887110e161c7438a87f704ee0db495e83c50fca14343f59285218a47bc7f1876920a94a1621482050fea0b349424cc5998a02da942c1f9218a3f8c9428400a41f48843fa82cd25024a5c3f3920f207e1f9486a87eaa57b1fd41b690c6a41f1fe491087f5059a1fbc3f492970fce3e44388871d0fee44341b68279218e0f143f2842908ca483c3f54f6f9ede393a907c7e7218a483c7f19138a43b0bd490e529ba5361fe295dcb4710a62d1295ccb3104762cca95bd03722614ad6773844d23ba02d2959c7ef2563080c88652af83f24432956c983095226028f0d0ab1472478485852ab9402494c4ff52a994fe05fc54051e1a3c22a728adc53b0ee6456a953cc0718120c7c18e8df0a4f73c9c89c927324f54a9682890df1efe37a46fb52a3a18a06a47f18eb6a543490c8c8529f929e02744a8529d96f621645bc529b8d46137c89752619cd6380294bd29724c14a663f7816d221d4a5e3f780fb02da443a94ac7eb023e3c9a904c7f708d24822949cb310bda2cca948c7f91db63e1c896528f96f62de412c824f10013c860228f20a4c349843f54de18f8637843e2528da1964a2e1f081c4a513280472d89fea1fb033487e52879db61f0a942c1bb1ff602dc8288ee70a754a0e5a3824116894a063f78173221d49fe86a87f4a4f3437c6fb52618fde03ec930910ca4f73ffc938525fa1562ef470d907916762e1c82bcb4f16d149961e691caa0e341c42178e80a4c31fbc910926124ca03ec04083cf1e4e3adc0b99057059a1fd416082b724e6497c93d924124f149f67e69262a4f70f3c6eb926703f21fb2933c0811e4e49cc933927981023adc07d8fcf24aa4844934526781f638fc02c8f1522121f9437b925724ce14ea93bcdef1bd23dfa93ac17f2265497e0b987f71f221fa49208e391ed23e6492f8feaa0af03ec82b52738a221fa2938c87d0a75435e2f190d6a4df1fb4738911d19b2057c936cebb20d9499693287ee9a6734cc935cd4f1be949a67c1883d01d9499e6f78de91efd4996862879ca4c73e6440f90faa4c31fbc07d910ea4bf345c805525d9be2496e0c18eb6a4b30b343fa5257889a3b9c3fa8f21859a02d2908c2f1060237c292ad0c51cd308148fa5213817602d40d48ee71ce2144429d5051a1be4142910d2210fd548ce5bd825716f148be86580baa4431ffc91087ef0fd248bc886810b244e48ec72a810902f205fc9194d8b9b0e362c90951838a3614946fb4f39a1963ce267fd0cb038a0f9c6f852218fde48bc91087e90f3a4434913877d021604243f6923b02f23e4c68b8e711d6e34bc67f9182a4a312ac9285183860e460c734522f8fde080c917524d8246047c3f28465249a3e1269bcf791a6e37d2917d22f0fd548761758df0a307460c1eb52098fee1904904522f8fde488485f922f0ffe487439d87390f1a1fbc92a87f91f9e1fbc0fc87ed0fd23e4490887f7206e0bd41758f209f9f05f47e7525583f21fb4102920724221fa290ed1ef0fdd48be91787ef218a1e6a917c7e701021fbc07d87ff0fd21c643fb881f1f3248bc90e52539cb6384c8db5203a406233a714ce1716de2e2c84c909f16d62e1c714522ba4561ffa8fcc7f91f3a123c8fc52519f72128c7058df2a49f048c08f92391c7149362d79144a4970dcc7ac52498fca11947ce91311f5e35d46f985eb219137f613f80431bf9491e02a8057100149163be879ea487301c3528c08a1df14348ee8e909a8f351c8774ef18efa3bc2920ce3f1c7148fe7c287e4a47b0e446fa52338fda1f9c3fc92370efa394c8fd9230a4431ffc91087eb0fde1fa49199227221a042c084876b246d48c69189106a4771f9c7248085220a48e623287e4a46f1f9c3fc912b0fd61ce476891c50d3e3c948f291371c9235cc72a81790fda1df472992318aba44fa919c7ef0ffe48843f49233246148d66808583226548ce3ae90c5040a080c3e290bf040607e43f68205218a1fac39c87190fee484490390370ff21aa413d81091c69484610281f9218a484489e8e490102157489852318fde1ffc3f587e701f6020487d922f8fd6020472a81d30fda334407d87390e761d7486282050406415c8fa87c5095e033476d8efd0ff148a676d87c4a4431fa491087eb244e1fbc88681090f3a1e5c38e8eed021648a2916cfb91f2548a63fc87ff0ef648a489587a72457220489a52298fee1f9c33a867f0d0a47943fa8f85220e09e43f28e3f1f15479e3b291e6a44f1fbc07d8e66a44b1c2c38a8df6a447340489e52218fde43143ce521f8e9a44d290ed0c50f39486e18d911ea4332dec12a8b78a42f0afc8e552158bda412a909d13f224e146c7b64f9d8912123c6f952018fee47cc90088511f39363678c913d1b1a3dd2908d0c523de47d472a520f840a43140fc91ef0fda1ce4903913123ea392472a52078942481c81b520da40e37ca905cc071812)) (q (ReplayFast.packedGroup 6 0x399c10281f90fda340478a900722794b7e930817303e64b7c3ff8fe30efe4a5c109877f0ffe0f343f485091baa3744040858f1cca453c97082f12422432c0be92e381760fac0e252e19c7e03b47e6877d0fd9453e3f48f1522121fb48368fcd229d4b7e0f9873b0f3a1dfc2ce9296a47338fc7c18f8b24714b767c887f6a4b31ffc7ff86f724b244e296dcd872211484e3ff808103e61674733820504061d3491587c71e9e379490952d9811a3c9a96bccc9038943a611690e89cbb49cc72e52d5a40247a287fd0ff1ae23ff2930d26103e6166c88752d3a5a21fe2935d00524d60f02968c2fb216d4b3e74e83bca55344f46bb9132a03b381c78d5237a46e1fb2933c7ff20ce0adc7ca52379a0244ca930d261246e176c933901d0ffe0f243f4839b0e221ffc1b7905525520ef2965c7151e2a142c912501d8b3a48da77ace3f21ed499e91b85db24c202040f987e90e221c7411392670ffe0dbc1de92a9017606ec7ca526783e6089c3f487190fee1c4438e92370baa176c930808124ce046c0908ef5218a1e7439d875d0ed640749658e4f04f63c2a966cd3b038d4b2e3fc912b0d3e1e3439d87391caa45848e291f50fda40dc2579262a4cf3ca4862879ca4c307cc93087ff0fd2089c91b87150e32499c3fb52c98e2a3f62933c577010207cc73281f9254643143f691e91fc6499c3fa52c79fca1082962c17f1d6d49862ce9236a24f0c143fb4fd9840a1c2c9524d6384f61fd434287f8a46f07cc88750079c7e49a2810c22f0fe939f61798303219541be76687f4a5530b241698e9ca51b0f7c0e34e9d8ff23a74876503b823a05ec88b52038fd2451443d91429da7165c3ff52c18ff218f4350912ca533155c68085470a7e14ec2928802a44335cc918520f8fde483c0b687eb24424a5c94c87e91ca61fbc88787971dee042c91d91610fd9493692687e6a533483c3f7922102da1fa494c87190e221c7408581090fee444c3fc924b06de1fd47b290ed05a61a1489c8ef723dd483e3f592970fde483c085922125821fa43cb923b1ca61fb477b81791d6d48f61df83c106c248f27bdc7f9225e222c89552c1a5821faa961c181208b047473852c1a52e1fbc90781090ff21fa4085923b25824114445912b0c8e18f491092c3222605cc7bd810501ea1a6c351869f1da6480a6b6d0cf0a753b4e38587151db21f9c6e387e50e223b3c38e8ed30aba15846b68fe31d6e212c0bc903b0fd93b4e3858f250f3a47f43d387a90fda05e477d900d24e644247698545219d480e3f387f9111644ac34f86a30d3648ec31e87ef222605cc3888a491ef61c5438592890e322e4c3fb871d24062c34556928d0aba158482e87e70ff2222c895869f1b8e1f9495c92a9142e266c71689c71d4241bc5088a27146229048408a8d13da27dc5068a23147a3a945458aa71d3241ec73e8f332126422422e86a324862f9c323863d1d9e4a146258c5d182e40846468a9515423cc48479077167e35b43ce8fe3200e48dc7938eb718fa049408e817f02f246f43f68ad322664ab42e58f450f7a45f47b590131ac638647428e95088e2d5c59e917b1d3e14ec8b68e8913ea18545048b5f143e45da6b6c7a90efa1eb43f68e0102f23bec7b5900d1f26049408e8df9088e32ec400853b23d63ffc1e2505d8e2a1c2c7358f6b0a361494912528d8fce441c79291e523fa38243f681791f26035c9468fb8a08b1fac94b87e70fde483c08487f90fd2042c91d922121da0b4c5f2912f1f6e371c96092c3182e271c90189691fa24a6c822905d236615844f687e708c211742ae87190fee1f9495c868518fa19f43f7911302e61c4452492850e3a312c62e8b930e2a1c2c50b8d6d1db215842ae870b0fce47947ec90071ae235cc3d387a90f5a449c70090cf244a3dac30191249adb266c7168ea120de4a245088a271462290484089f7141a288c51e8ea5151e2a545528e9920f639f492187ef222605cc3f39021161a323455692a923ca3ccc54589831fb2424c550917d1ada35c48448f311d2a2544745908f1d3e427479a907713ea2cfc5048a1f14723a9c5448a9d216242448548e191c362cf459d8b5916aa45b45b9909b200e1ea43d687af18aa3a148bd8e891c52498480950079fc647dc75b52c38fd61fbc08487f902164b0c445912b0d361a7c3f782052476401c75b92c503f21fb2962c77d23fa075c0bf8f250aba44ca803c7ef1dee47ba769c70b0e2a3b649389109088e183c8928ed29ac72dec9478d63200d4b0e08487f9021643b434282d324764b0c82d81ab1d6d4b0e77b91eea36744146b791069b8f1f9c2328f85220a371c7ce50c7a20a441c6b78dc71f0d42fe80283c106ce49aa960d2970fde483c08592210fd24b043cb8ef7217e431a762d03f0fcd431e3f7911302e61f9c3fa836d207e1f943f590c71d8a46ca6a1cd4323694b063f387f5059a042408587190e221c743fb836d257a09e43f283bd078a14342328f8502e608448849105091e12248e292c1227247e43b68dcb0f394b063f5848f09123bdc1e683cb1fc647f46e587ed23f249447ca914f1a76056c0af8df49eb30db47ac520fa21a1fbc85f920f0fd549de81b8f18a41f4a5c91087ef0fce0814907928124ed477662a8f6f18a545de5ac8b711712426484d8bbf22ee464485a8b3b183e386c71390ab177a) (ReplayFast.packedGroup 6 0xf2c8885215a09648546dac23b0fc937ee919928f026e37d28c9c5fd22454b9e1b692e6a1bf28c42a58a2e9eb707ac7ad5359977e42147139358a6cf4d9c5a34e6b8fce1c543858e6b21be48948658de90a4a37ac93987bf007200cc35386ad06261aac35491931be23dac6fd8e0510063efc6f984e3224236d488252e3a5c64daa9b6c7e709ce47229b5c7f921ea0bd46f88ee507c207029b4c48d1be54cee3e587fea6bf4d7c3fc935d1dfa4cea9afd35f0ff133163fc8ee7089a1fd41628cc5016948d691a8df6a6cf18145a253658cea19fc6f953638d0a04243fc536183d64cf29afc2eb061a38d29aec7f91be23bf417a90f4a65b1fe43fb90c126594b663f5811f25b14ade3f38f9d256d477e07d92dca5734ae48ef87e4a6b701f46f85359983e42d29abc1eb0fd94d562759114a4531df49145331a2623c6472493309def107c77b879ca6a741643428f94a43f1bcc90f53518ff213ac876534f946228bc8c0c54b02be1fb2747c16d1d1d39ce2f680231ce604a48c0812aa3071fb429d8e6b2532442489f8d5f2306200a9a6c36107be4442821cde120861f0a999c64126654d2e1b79138a693307c9a3cea3183640aa9a2cc5d1e5a3a229a1cb470c022d129a0d1b713fd4cfe889883f22294cf60fc8226a6770c4465a53399d8e3faa99bc4a1094e3efa99ad30f07921e5a999c3990fed4cc60bf9116a65f07ac71b87eca65b0bac71a532b9c923ada994d2950fc94c9e23687e8a64b0e5c1b383bca64705ec7388cd7038d4c8631f88029d433b8c1de4ee999be3ba2723cf410fce3e7488251db8ff2441c8d991da9f4300f47d050318b3a1fba939c085017d38a63a786a91bbf1df43e24fd99fb2377c71452a19bbe3f6495051919fb2377c8c851779bbe3f648bb50879bbe421a850cddf21414a4e94992732061422e9399293211542769399293213941f6939929320f93a6674c8e46a0f73a6483d4e33a52638ca746d2931d193fde9498ff6a0e74a4c8394e2fa52638ba74dd2731d3538b67168ea0a2fb4a4c8be50b39bbe42ca842cddf210941fe7ec907ea14b49cc85250b59fb242d2815cfd9205545d66ef91749c4f377c713502d9bbe40b2814d29324e640a279ad29324e63cd298fd27313e94c7693989f69c7b38f450952d9a5b21faa7f4cfe90fd54c6e17e8796a6330f3c7cd875f1fe94c5e2f59036a17f42fc1de5315859e4592989c5770fd14c463f38fcd24c61fdc38c92089e0b3c143fc530f8e760f3c3ff51dba1da3edc897867f23b546d66a591b4a61b21c495a530b8ffe0f34984c36d20a94c1e2cd859d20b602047269305836602ea981c3df1a7e071a980c39b25ff05cc8a352fd8b9e16f488a52fb8fce40dc89b50fb83e6020487d52f982da4bde13d8e8ea5eb151c29f8802a24f38fc23491271f054bce7ff8733259d4bc686580b8a42b1fd422692149dd3353c77452ef8fd60f247eb52ed8fda44f4441913e9c1f17a470752eb8fde03ec887519b86d2466a974d0a71d5e43f694e90829b7b33646fa4e8f86de0ef2765c2fd060a3b2c3fc4e3b83ea1faa71bc7830f353a6671e8e99142e38dc4ff8845140138b69498e2d133a266c71d8e8ea53b2e4494e8b929bbf2f946ef87f517ce36f481387f89b7b2f948b38be69bbf2f9482c8be69fb331347718c4a9c7b38f4939c9eb24e627b2949c8d125261fd422a88cea527234402388ce9c6f284471b4e8fa2fa3a3a8efd1df25261fd2940c57725014b9e1668f94a5b71c2c9128ebf25b5495e16083cd21794b463fc82c925a149862268ffc9e57215c888521382fa484a8dcc94f2372254296ed2dd1e5607cc930816d0fd2495c97387ff1fd24b740b9859b10e2399c102820303f21fb438a87191fb21fdc29d915b1ffe44446838ffb0356377c75b8dbd1a023c5403d913d1c7e37c490884bf21f94b9e2d092dca5bf4b7c3fb52e5823a06927f4c50d1fd23a428a7cb31046a2cca937c2331e3f049478f5257a5ba495c3ff83c9079e3cac3ce51a19a9a37d269ec11d1a7949d676c9274a0c7418c3f64f2b8b36431473352578b424b72778c58d24eb494c0e3529783263bea96fc0591f154b760f9808125ba4b7c94b92751de23ada951c2cd227149d63ff8e6503e649d47e79210a4eb49840b687e903e60e740b8816b02e61c6493a922524b21ffc87780812546489c2ea858f1d6e47d493480590fca495c29d85291bd237ac6f287c7217a0f7479582d3059a0b0488891f322421fd41dc85ed21e14a8e93087e9010205b40b981f3259214ec77392a3017949d63f481f3010249d48d09226a5c705f40e451a18baa3adc0bf817923421fb294bd2610fd24b7c0b68173252d49d610281f90fda150493a8eb6a52f07cc87780810b3a22047338eb7259206a429d8ee701794b7e96e92610fd24b7c38a9296a5c349cc7384efb83223bea94bc7ff079207cc7f1877f252e084c1e583cd0102163c77d819125c20bc486592e2a5c307cc04087ff1df649cc732817325c249bc8844efb9df61df43f6526f8ffe39943bf80810fd207cc3be926ea427024c0e2526f8fda3f340bc926ea00f056c3f652dfa5be1cec93087e902da05cc38592251daa401c1e487912425401e39d81f30f3a1dfc2ce9296a5bf4b74930817325be0f243ff83050fd214246ea8dd10f2202043f481f30b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x4e543958d00a7d748f42eb820522194fa66f1911a9eef3ddc22392bca08f1fb43c19046a7cf1df42de8f18a7cb1ffc15790349fcf0c2c40051d7a3ae3f9c9c587eca6b702449ad53e38fd24ce471c53e187b6416a833d067056e416a9efd3df011601e48658efd016d4f7e05a80bd01263bf29eec1f527a94f6e68f90f6a7b30afc04582ff23954f5e3f68d01206e4524443913ea4a349440fc9150a24f119489353d582da443a710cd012405362e7e28efea2ef40548bb4ec5a3b23b12998d3310fd536066c08d8a9df7063477d5249a4921f9a94cc55b253139ce6988e72a5e74bcc876502ba0563882751d02b1d4538f671e8a28a63b38f45134e2d9c5a4c72962c5150fca049c3f5523d81fe1f9c276810b0fdd47e624491f89de33e6c77852cba5961fa2952c20525494ec60fa93b0998b112c6625323a6461faa992d3252479449e89387e6a5b74b6c3f451e78f4a479a6adcd5b0fc946668cc87e89d933b243f5536ba6d61ffa7adcf5b0fdd4cbe0fa932ea61f4c3c96252598dea4962975c1f725d540ee81d87eaa5874b0c3f54dfd82de37f295ac453256948ee040923aa4cb0af49324f679ece1fa29d5c08b275539ae1cb8e6aa72f4e5c3f5533fa67e1fba920d1d92481498e93187e6a0e341c43f253d3881210829e8c3e11be14f3e1ef8df4a79b335c69c8df4a4bf1dfc3d0538b8efa3c6298fc64125214e9e5b48b6b274e2d8285dc7ff059242ea74fd17d1d2a3a7c98f8aad253e3cc47198f451d26386474d938b167a28e45a98ea716da2a245c58a9d213242c492f9358a7972dec5bc8b47168a188c3008df29b7743846dd904aa79311347ae51538806454a74cce9922d238b498e8e3d144e29048408a8d154a3cf4844917d1d2a3a7c98f8a0f144628f47528a8b154242547a39077167e45c47fb8e931d36287c51c8ea715122a7484b8f451c322cf48c88b3b1c3642ac85890af155a40bc800929f20514f1e5a98b4f16da2da45c59284a76f119c8825015a57240543fb4ddb9bb637647fe53bba77647649db93bb0aee1fa28ebd1d70fcd4f16724808127114ede16487cf0fde4edc77951d9a3b205cc3f753c38fce139c88253c1a61e1faa9dfd02d18414eee3e793baa77b4c2c3f453bb85924eec3f7859d0ffd4eee16487ff0e764eec9de841f0f2d4ef69dd82c90ffe1cec198859d221a43143d153bb85921ffc19893b72776167488753bb85920b143fa93b70ffe1cec8b3833106520cbc0b68f91245616743f5910d25ba07e410190c50fce1d343ce841b0fda081438087f70fd21c2c38a92c91d7e340429d8f15227a113471f84bd240e1f947d6823b21914ede3ff873b083e4eda9dcc77f0f394ede9d887eaa76b142491253b38e3a1c441de53b183d647f43f653afa22206c488b4eef8fee0bfc77753ad94fe05fc540527d8fce07bc93e537382f24dca9d5c2c1079a43ca9d4c5e521fd4e9e5af92bb213d4a165c38eb3273a4a128ebc1ef23ad4e96890888921c54b5e66892d6a50b4d149428bbd26b14e8e38c879aa08335bc820506ba0d64e5a9d0c0c51c814e7e7599359177a4e7683c8eb1253a2e029cdc11f02463d9c3f2539982b6470a9cbcfd71062445a8cbc313061e465c7028df0a72b1fb43be91329fdb3fb43f353158ffe4c5489c53938fce13948e453918ffe0b2489c534ba6961ffa9c7ccc91be14b9e97387fe9bcf378c6f387c6a71b05cc2ef910ea6131ffc1669308a717287c5108a17237642927bac7d31ee936363e98d8ca7131f9c2759104a70f38fc02c8e390a261f929c2cee7016d341e89c8d0722214e0e98592dc9cff026404d8093012e1fdc9088e7f00b23e3c86550fb8fce03ec87d538184f20db41e25085a2e62e2484c8bbf170a41e45de90851702429c5dd908720fe307c9bfcc21182e3cbc8164f0fa2fa3a3478791b8a6fb0f3415c82f5200708dc801537b930626049568fb90fd94de66fa836107b244428e1d1c3269e3aea787c9831e1e260269fce2325c7306c98bd02b18ad4c363f28cb900263a2a9b8c94f012a254299dce9f263d39ae1b383cb1e3d4c2e388930b1cd61fac99d87710bba1c6438587150e3a1fdc3e787f925f209ec164810920924dc488a8e67221a4c3465a82eb02e61f9c0f587ed262e126c2ca8499239248ec88291370fca432c71f856109524b8c05f8e5b1cbe456c29d83c51f2a0f2c0c690cf1a7e3424703935d1bea455c6a680171f114c5e3f6930d21964c5a985d33b0e321fdc3fa92bd04f20b343f287cf0ff2412417d930b09364722985c7190fee4cec3fa87cf0ff209e4166904902120bac3b887eb1cd61774886836d2272066498590cb23d14dde07d810b220d48d691a87eca6eb397c0e14e6b8e221c643fb87cf0ff209ec99d871d0fd61dc4164810920924dc465a92d105d639ac1de8f95041a34249ae80790fce07e486581ab0fda02ec05f849b0932472489b8e710fca12a400a91569cd71c643fb87cf0ff209ec99d82c9021232d4215904905d64b449b887eb0e221c6438587150e3a4cec164810906da1fd49868fff0fee4be4102878b03fe07e486587ed262e126c24c91c9220a1f942b0855f0a76414473553178fce02ec7cb8e4900f21f946f8850d08ca382c7fe931722614dce86581c4a6e31fe413d82f520913c7e11c8f1ea6df09ec3fc536b86ce) (ReplayFast.packedGroup 6 0x4db405d90cb05ea43ca911c6bd1ca54c66685859d0ffd5056a0a87110fd15056a128d0b0c8a1fd43ff8109040616842ce938f1f86399c3f291d9207e1f9aa13c2eb061a0cfa685cd0b284a080ca1386bd282a4f041e48796a82b042488694250b3a42ea685d4270d7a07d40f58e530fd93bee08e87e4a84f5094a1186bd284e4f041e48efb0f3a1dfc9d883c90b1e16549074efb87ba080c1e483cb079a4f043ce877f1df64ec43be81c71a160712a13cee3284e50547678e8ea84f509c08494251f86167485d54158e221fa2a13c2c9284a509c1ee8400a84f1af4a12942721761dbc9d8542786da1fd408482c9256a3ffc3f491d9284a1af4877853b259244342ce90baa84b1ad435e9425284e50543e28fe31f361d9c7fa54158efa1dfca0a8791284a0f2498c91d90d7a1ad4a1392232846042467190db0fed338e1e493e31d221fa2a0ac7ed0efe4c6435e86b5284a509c91182c928460424a0a87971f221fdc0fc910d0b3602ec05a81790132025c6608f93201a3adc65d8ce3079a20048658d1d04e6345c19f5429a58a3c9aa0ad3c121863ada98cd4250d7a1ad4a13922326321fb408481f9044d35a686d87f6a6331df4a1286bd0d6a509c98c83c90f8a3e6c3b38ff4a6331df498c879ca44707ac3f693b10efa4c6698c87c4a84f04241029427044e4bf49ab5427840a0424a139223032e17548865223a84e4b148ec942505921ad435e86bf0212488c0fa81f303d635a43f387ed0fd23da43f2877d2762394c2e687150fee047ca0a93190f924af46ce8647256a4a648ad905d2211488e0848205284e488ca118eb6a44706247ee910ca84f476410294250592508c35a86b90d7a1afc08494270fca488c3f688870b7a17348868e6703ea1f9c3ce8fe30f361fa4a0a93191bae3e440b6870b0f921fdc6ce92bd0c8e4ad494c911702fe460c7318ebf0ac2378c79291052246126404e80baa447042410281eb0baa4432a13c2051ad217548864d6983d61fb410285bd1cce1f9c7c287e90b5235a2a12d4230d6a1af408487ff284a509c0f981eb27621f9c3f687e927821ce439b8e530efa488c97e82050b9617348ec816d02d605c4a1490370b521d3c728911702fa466c3f28d6988ca1434884519b8efa1ffc3a78e510d6a1af43e48d9d09521fa476787190fee3b8c38586b9233635a48848ebf1bc6448c2d0809d017602f419283291dfa00cc88f519b89523b3c3fb87ff0d6a1ae48cd87f50c8e3f047b691230b4237e404e80bb064a0ca477e911fa23e3892728c7e9258a442423287e5024a35a2a14c7ed0d7a1ad43ff87e70e721cdc3be922325fa47642e685cb27821afc7c2910724621f940bf9117024a1d746b4c45d0ac235a43888ecf1dc61ffc35a86bd0f9236747b7880320ba0f147ff853b0b42111c9c787f49a832dec5bc9233049e09646fa90111a81488e3f68de1240e488aa13d4250d6a1af40849427221a081486287c523de1d743ff54278b3a1ffaa12c7ff021207d4a12859d255d50960fa87ff0d6a1af408487ed284a509c886820528521fa43ff86bd0d7244d43a781f51de64764084910d28461afc72887f70c824ce4a1587f50b4206a416290d525c21f94a1693e29ca31af435c913503ea3bcc8ec8109221a1ffca118e51267250ac31581a925c238e2728c2f90e9a1d3c0fa8109221a08047798ce523b2508c35c86bd0d7e3b3c2d08171073239443fa9249017602f415893871f063eb487b8e210fca449c81f942da5ba391a710c033003e38829c3c1f51c7e4e1c72387e5003a00cc7ef8e219c8640229c3ce3f25ba4e1c7105249873205c467281f503524b8475b83d3219647cc70690f71fbe490496e92489ca30be41628e5127b250b486a9239067e4b5486587e50616491c723542d8b4247a2a15c6410fea16848f454298eba1e3c3e254278b3a1ffaa12c7ff0b3a07d43ff86b90d7a04248868205284a1d8491554258d6a1af43ad878f0f89377e2e48ddea8471afc91d87e8a8433ee47c2541f8ff21f6c896541d8c8a1fd2a0dcf9b1ffe1d8c8884d479a8e3eb2962d2c50fd14f661e993d89daf38fc2328ed71f0550663f580852529505e5a7907916de2e12a0acfff0ed244e2957d2af0fdd3d3682c8f4ca8271f843cb51e18fda2b4c86f91e0a8233d0c3f3540f84f23e2aa06c1c9109e070a9c7c2c521a94c9e99387f69bdb38e46f691089a1740347c98ee91a3a10b27a7c49d1e9d347668e8d0b271d3d969998f64a81709dc87a5409807602d2a03c0590fca38fc96593871a02450a80ecfff1daa40741e24e9fa58a39c2966cee92599408e81191409c2b2ab47168a0d1c7a288c5219081151a2a947998f4720f645a48b590771c2a2cfc8be8e952676282450f8a3f1d4a2a2c5508f311e8a386459e8b5922da38cc74990a51d0e3a9c5448a9d216242ac70d8b3b16aa2dcc84d8e9ea80b1f843cd53a5a74a1fd2861c1792185500e15d90f29e9f3d3c05d54019092445a7b3c7e90a1a3d9a7a1c46d22093b3e7678f42a7ff1c443cf50e5a1ca21cc88d51959a1246529fec7f90fba3f867f087f8a7f338fc9fc4f538fd211b47a953fb8ff243b499992cea7f3037c88253f79d8e0bf48824d53a2a2354c7c953f5a01a348c8a853f396c24aec5af53e7a7ce1fb29f8d3090fe94fbe3f68dd30f0248da9f6c7ed1efa)) (q (ReplayFast.packedGroup 6 0x5212a2bc7ed15a6473c8559456a95f3d1c83b5487a90e42c2a56c7790f3552ae62e8e88a95321fc8a054a7a92e3bb43fb531fa63e1fe2a50cced2941492692487eaa1f7345469190faa8e30f4479350a59d26386c852943f1e922d54a385347a05a4d1aa52d3d90fe941963f58179041249240e281c724260f34832841319fd49260f79248a9474264759929d170943a601e90e8a9430adc917549f8efa1e8aa4ec6772389526e91e910ca4bf1fbc0f9920f23be497aa4cc8792281525e732927c9d2b3a5499d54958e161e3491a5493a23621b48715491a4324d62a37ce8d28dd34fe8428b81268a429c8bd943d22c6421c64792431a7d523e0bf8fdd272935be6b78d73229152363fb8719241151c6a389452a9171fd45699247144650ec3f690df147a3aaca1b8aa51e663d1c83b94331d1a3a5499d8a09143e28e4754943915423cc47a28e19286a4aec83d916b21122d7c8b891e11c3650fc5aa945316da428c5c590ad1c0640bc7a490a51d2638cc4c18981096212b499c5489a31e125a69fd02d1a7e409270ace152149521e8b48a9ca8e351c48515417a73e505c6f95485a87e50d495054838f5a3deaa3dcedb28f552065c5942ca8ff056c6fa547d8ff23b6c7bd54058e325012a3ccecb28f151ee3e187c10ef61d646f9547985fa44b2a3bcedb1ef551d615b82c11f9951ce1e18ee3282550360be940ca8e340bc856546f9d2a3a5c4ce92ad1c65394672887e8a8db41e4a18546b9d264292a34c7ff06de4e4278bc2371e2d519e7989446a8cb4244a2154579e92386c817943f215a2d5485194569ca33404728546387c20acc7ca544d8fd24764a2692fea8c3323c8b152298f9e48a2a2fd431287a4d26713902d2691517670d943f28b72d54a295459a89a451aa2bcb7328a551563f28e8b197200340078800a8a7385c5b793a728a32e2c701939ea89f46947444d3f983e34faa26c8752211512e1b687fea893429ca1e54479e8a510c8bb54459e8a510e70c9434a39f28c48e78a2ea6731fd45af9013267138964c193a113014ce65b693389fb33f6470b93f316de38928b4cea72881453e7a290ab1c32386ca1a914e9c2b38cc749531ba636224c3cc539994624e6451750159c3650fa8a7d43f26b134c66988980a50f393c94353ad8f061e6298cd319275a453c80a8e14a3c34eb48f04e99a63240548a793ad1d314e9e80a93a6a677453c99d5085a63242127ecd01526323f62950d319254145de9d6931922ed4a4e80a93ad229e4a4a845d3ad229e4054845509da75a453c84e507da29e41f2756d3191d593a4e8a78e92a11b4054846509fa02a427a859d3192165385e80a8e16a2eb4c648ba5029a29e40a279ad3ad229e3cd2844d015211140be9d6902ea0f741ec9d691689d074eb483d8e82a8834eb4544543fa02a2ceaa1ed319177538f671e8a409c5b38b4507543b9c7a290aa1cd3ad151550de9d68a8ca86b405459e5433a02a2cfaa18d319177950be98c8bbea48f38b450652d5968e18245a2523996da2d3c712cb8b1c49505e9a190569e573cac82d4d31930646c46985191a25e3edc6e28df299b3336466d900ca09f01e48275359a6322d645aa8b7317124264701935923222ef49f994169c430f740e34f4fa47a3d3a9c3c1c919ae37d277dcefb1be949260bc8e4ca33f467c0e3542d8ff2305c921939ea857253c41b8950a6834d045005339969e38965b4939fa6324e7a93ccdeb24f14ba679d92e8a73f2e1c9cf511f8fce11b4898519b8e221f743cd4e518fd23c5443a91469fe321942164e419c5e38cc740898313024dec6678e410fcd4c76680860325e941ee71e8a4920f538f67168e3d141a4c7495cd1bb142d4eb69d687eaa02b40543fa92b91fe21fda6b1cee32496358c7504ce384e609f44004e2d9c5a453e4e3923d13893fc67f8914f0fc949d67059036a6db323c9219025205a34fa9c5c7ed0b924e2a80ec70b0f021e6a90dd21b22c534c625987eca5772d645b88b7316be4aec5a952e39c4e40b460f92e2a43740946474e5d8ff21a1c78252239c923c9a6dac5ed1b694476770911ca7770e3c1ca8df49a4f11942898e389e873d0c3f34d2b9a56349c742917b237a3a2298ccbb71d9e2ed2a12d4250fd5508e10290c50f8950563d187970efa07b43f64d0b8af638e2a12c109284a342c3ff9415058a1fd432087f728461af42ce8f5b1ee21fb2a11c109284a342c3ff94230b3a3f0aa11c109284650946859415065e0b143fa9319277618f4323864106520ac415d87ff0d7a1afc8ec816d0e02488c0f981eb0fda39743f285970b42486a72ec7e70fd2143481f8f8508ca11348848715093e4a6290dc1eb0fda08340f987e902da05c40b591d90fee3f7c8f980bd1dce00cc9d8877d1ca61cdc385921b222e3974a06521b8fda1f9c0bf817d246237c4254921b1c85488e68587ff021250942ce820322194c663ff81f50b3a4ac2a0ad4151d9e342c3ff942528461af435f810904064c647ad8fc3221a399c3f691d902da07d43f387e924463b8c7c8870b0e2a1fdca13877d0f3a4f0439c8d3102fe05f4918849f206e382c6f882f5239643cc3fa82370c8e18f495a87010fca14348c14d31a84e1ffc88b92c51a6240749b6927521954db62d080baa4eb0bd48e5833f0fea109495a92750a7534c60928d310fca) (ReplayFast.packedGroup 6 0x475e3f591d70fde1fb40fc92269b7b0f7c7e68d531b7a45428ebc58f28793c1678287f4a2cb3b3c19790eca04f409c8b251b1a14e388a732c1fb044d418e7678283283d34bea1286cca87b21fca1e5457a3d620041d59456a87b1fac0408aad18ba323475a8a950fd61fa4524943d1a5e437c71e8aa51e66418c2cd89691cca4a7c8d881f303de2c2c5698f4720ee475c8328fc72282463427084f109d631f43be94050fee2e4c77c8f9b109e06ec7fd87c51d0a47a46d0869f0d621adc359869b22f64074729879d1bae51bc82893ed1d113be69218aad152a437c71e8aa51e662b4c7a3907720f63be48448a17253e3a344ce8e95285e28f47528aa11e623d14a218b5922da31f43f58c5d191a3ad49b5949722223fd49738e2506c2305c3fa8b5f1c664aec7498a1f23c240545aa8b6d17164b8c93292a1170a51b47138c1f268e1df49b3940705e2484480e8e53219605f48668ebf26e949963f59219246637c48658df502fa070c66b9116a1f337c49539490a0cb475c3f591b103e62c2c5568a9514921fa469790df1c7a2a9479981ef15a63d1c83b907b1df24224a1e90630b3625a494f8e8d1cca285c62e8c8d1d6a490c2de877d22824634a0284e109e213ac63e87f7133a3a54a178a3d1d4a2a847988f4528862d648b6906521f23e6c1ee8ffb0f8a3a146d0869f0d621adc359869b22f6305c80e879b1bae4a248288a09143e478480a93ed1d1251bca489265059a48ba9f6c77d0b7a1fa462991a523ba4fb439685411b0a360c2c383671cd644f488492292272357c6d982cd1ab6200a87ccaad152a437c71e8aa51e662b4c7a3907720f63be4844929f1d1a267474a942f147a3a945508f311e8a510c5ac916d17261fdc63e87eb18ba323475a9213292e3fd497392111c4a37c460b87f516be38cc90c92bb1d262e2450f92e323c240545aa949116da2e14a368e27183e501c9a3cb4f16d241e45c08e8528924d1c8bd5407968e2d149b385fb0c0e501c97a90f9274244f2832c77d0f39475e3f58d2f287a1df47f151b1a0c634bc3f591b125ba394a8d8d063287a34bc8d893c10fd6166c73287e923ae1fdc3be9404a363418c3f5943d1a5e166c73287e91dda1fdc8d891d79f9e48443f58eb702fe16f48a0930709d60b048eb51b1a87a34bc3f5877d1fc5418e697923d01f616f4a54549785820f3482d4d2f8fd650f43f487ed02f207bc75b93c1079a3bb43fb8d2f0b363994a4b84eb0f2e1e7496e877f29523f1c8314d2f8fd21faca1e87ed02f207bc75b93c11dda2e4c3fb83cd1ce234bc8d8917d155a2a5483d8ad522d6292450b8c5d191a3ad491e80fd182e166c4b4929f01f641947198b0b206252a47428e97211231f47e3924322f650bca188aa51e663d1c83b8eab0e2a4e6495591dd147a28247448ea5143e2a8451c8f3122d23d1454e944321622d64855916d202a52449ac9373219648cc1ef93869d574f043cb543d8b3a1ffa874d0e90fc941fe9e08fff0ed24442832c3dd20c9428609d81c6a2eb389ca2493bfa77e45d2756cead214142ce859907ea2eb45d483f50b5a16642d2757ceaf287950eea1d8eaa9c7b38f48405431a8764202716ce2d1449491e9238a24a85f38b45114e9ba48e288a749ce931d353ace759942e9d633ac4a184e1f9c3e50ca70ece1d28693aae7559436a1034204a1b4ea99d5250e2752cea528713a5e74b933aa307460c3f44d819b123602a4bd4970fcd4fee7f093faa92b1c54a4a4e739ce61fd294bc18d252d4e3691e938c9c07380c3f54fef9fde1faa93fc68b24fd3ec62328fb0a8c7518c3ff531b85fa4c6aa11c2032845349669292cca31b16743f753efa5621fba9d8c7cf2761373e6e793eea7ab4f543f75257a4ae1ffa863c6b1218d372691e84f29acf47640ba54a9a9521fba932c30124c937f607c8dfca93352643f74f2b9e561ffa872d0e50fe94f769ee87ee9f9f3f3c3f54e7ba78239ea6b2cefd245d419683287eca9174b8c85352398fea2d849419238a8832a7450f9440a53b19dc3408df2a0e735d42684d95980e465c6045457874637d269fcb7125762d8284cc7eb1fba393283ccb8520f250c45c49099285e3cb462e8d3ea5c74264a175077a0ee50caa28cb6928a14ba69199358a51b1fe434384e727f93f2e7e5928d1be949960479264a73b4e7497492e2a90f28e4a4394569b271a8c35088031b2636526abd46b1e913fde7fb8d5720e552bea579432a517026c945518ba3161d22701c11b030239c284dd09b1c064a745c454918fee2e4ca484cb7996e4042760c7f90d4218f4760543f8fda031c0ae9150a82f469ca0b4fb19c7e11a47d887f69fdf07bc7f74e1b8b1e1fba70cc7ad225d510651c9168a14f385c9d38b6f170e2e049ce90a725c750c4a1e92e29d4f4b148938e38a8df292450b9289248e288c3f490df147a3a94a1c8aa11e6251bc99d8a09143e28e47539441153a42c48488e19286a2d648f08e1b287e2d545b98b5f16da2e2c3fa943b210250dc552907b1e66424c844916d1726426c569899d0ff2490c60b948b288e50b46b28d670a7e2dec5b492a9227a2d3c6e493431cf237cc8c68e09096e4e8425a54a3a9462e1c974942f20f2517a6fec0571bf9487e90f87fea96322148a0527f9e9a1a1493f548582f205f456991e11be23d1470e8e1b2432))) (q (q (ReplayFast.packedGroup 6 0x14dc3f5916123a61ffc1e481f71e4e053475b91111d9206ac99f4ec98b363b229e9c39327a53b263f5916123a61ffc1e481f71d924b143f48081207a3adc70192d90fca419c79080fb28ea0dbc98a91111a0e44e416682c10fea3b349318e3908d23ec43fb8cd11e3a48e2a3ac7ef0fd645848e987ff079207dc76492c50fd24b643f290670e220dbc89c8e391f6251d43f685bd22813c863f5916123a61ffc1e481f70fd2020481e8e0325b21f948338f210fea3e0c1b79315222244e47668ea724c73b8c21091b522ca0f127c1d1d30ffe1fac040916103ee0f2496c87e50fd21c44753506789361fa491e87eb22c2474c3ff83c903ee02048778eb720ce3d7c7c187ef24c61fdc73e91df1c71498e91e87eb23a61ffc7c18e6722c207dc88787ef0fd20f2404090ef060a0e649754f838fd645848e987ff079207dc04087e9247a419c75b84eb1f0638fc7af90ef24c61fdc38c8e38a4c71fac1e481f7010248f475b926319a248e46918df105824c1a7c1cf831f320bcc181900aa0cf419c3ff51d38b42474a73ec1f71fd60c0c2368e3f03ee3fac7cc82f32015407e80f87eaa5634ac43f751d39102474a92ad0e90fed4bae3f581f71d6e05fc10284210efe075496e8f19248249a2725d0251c95474e3f5808123a645840fb859d0fde4bac91380fb23b207e43f487ed23be49543fb8e7d1dae403c3f28e3924fe4b14877850f1e264f04915874d1a02450a73ec7e90fd645840fb87ef01f6020417982fd060639f405e91e901763b9c3fa9027274a3b3476594792582412c6bd869b0d3e178c98f8e051be234146e4841d21dd37263f48e390a76118c2368d5d1bd6372473b918709e949563f5859d0fde477c913916125d6476407d808103ee0c1476b87e500b249a492a927f25c23fb292ad2550fd53fb68b083050fd607dc2ce87ef01f6020497591d9244e477c76b87e500b249a43f48fed073208140b581711c723fac26192671f5a39fc96f823b017a3b9c00f904b20323c4c7389425278248ac8f391f49daf1fa42868ed71c7148e6182839908413a9e7538f26a54f2d845ac8b7121362d549539238a3a740c43f487eb01f64b74040916103ee474c962811f0fca449c7af8e38a3a740c43f580fb25ba02048b081f71e52474c86287a2a4cf3b3c13d8f60a2c345847299266a2c31fac8ef9160a81b024ca065161a31a45829d3ce17274d45668f991589c4b16ec712531da63a17e46805161a2c21ffc1b787e922c21fac3ff911d22223e6c87c8ee31d3a49f41e192671ac61c541ee8f7d1ede1cac0908d01272e05e4a474fef9b6a3ff2712c53f1c0149f638887e8a23b1fac3ff911d24cd3a763f487ff1d3a4c548888d0722724e4416083dd21f245840b68b0b152a499c86f8711149238f4552907b0fd6358c8ec87ff0b7a450491e87190fee3934a4c808124fa2b4c79e9089133a38948be8e95182e3fbc5af87f512d213c42708f9b18ba2e4c38a870b18fa323475a8e851efa1df4921917b20a21f1450086b30d3e1a8434d8a090f3a4fb47168e89147a3a9455090951e8e41dc8b883df253e38cca358a21147245a454e90971e8a510c2c78aad22ee5214919906a9d3b1ffc3f59267223b1df47f150f99ca6499a91cd23921f150f60d591109ac71fbc07d87eb22c21fbc0f9816d221d45868b08d630fd250f43888e5324cd3f361dd91109ac71fac3f78d6301f64b726b1ce5324cd4bde8de8df525d23a227f7c2cd06da44e28b0c58f0fd61fbc8b080fb25b945863f587ef03e61654907877f0f35475e5bd825d16f139362759140a6c3427c79d5267a4ce4d8438887e8a6c31fac3f681ef02f24d847264eaf8b421ffa9b0d3c10f2d499e3f580810fda499c9b08eaf231a1ffa9b0c7eb01f64d82757ceaf0fda475c3f487eb03de45849e09267209a3bb43fb8fef0242046c0bc836f079a51cc3ce879725ee1dfc8138d631f2a34ec1f08df51f9a447297bc7eb03de45841e6836f209a1fa49e087971dc63a8497b8ecf1d3a4d4491e94a69d5f457c8eb8eaf0fd61fb4933904d03de45847f78fcb0b3e1ffa7e5c7ed0fd64d84079810103f241349e08121023605e40f7836f079a3f2ca398dbd074250fc7d95267a3ae1fb40a68fee9b7b36f40e34eaf9d5e1ffc3f587ed24ce164c92f52678b321ffa757c7e91d5e1fb48eb92671cca1fbc2bb94b09c071fac09083cb1d91499e3f48e6524ce1fbc27585c10aee4502933cf210fea399493387eb03de380c1b79065252a3b243f28121291a3b746fe9263018e0304a3a9457006a02d2832c7eb27820f34a535267a3b2499ca58c7ef247a52c2933c7ef0fd247643f581ef06de221479087f50fde1fac8a0859309d6499c832929522721f941609310a0cb4f041e68eed24fa1fda732c7eb06de03ec8ef8f210fea39943429335262939963f581ef02da03ec7328227221e477c83287e5280a1fa43f581ef221e41943f28fc71c060dbc904933528263b747378ec92852074c09092631c9e1194a34947b091241cc7d754698e724734a348d43222150163f581ef09d64cd473787e903a6498c9044eaf9d5e16443f74eaf8b223aba832c7eb03de4cd494a4eaf8fd61fb48eb816d2099497e0f7920f24be489c0ea8e54a16b3ac485a8c1f210e43f6a2490fd1d5d36f63f683e11b79350e9678d43077d) (ReplayFast.packedGroup 6 0x3ef42a291811bea384491287d10f2d3ef69e083c91a661fa42bb915f0fce450c7de87f703d608643f687d1276249143fc4fbd8332457c3f383cd1f7a1fe48a187f704f61f448a09499247a0b2405d80931dc9450e3f4871908da450a734c3c92782072c7344eb58fda40dc6f98783227934ce699820f1f8e3ad43e894a89a670f2c9f18d331d6a0fa40c683c927821f448d48d491a72163c0e287e90aee3bb43fb94911cd245046aa8ce91f763bdc9c087ad1ef61fd2674d3c107921fa43e88eed0fee32cc6748d491a52384c1e58d3304f63eec99a8f0b217e1c546618e5b1ace04f47188176a92307ac7344d3987d206342c781c69aab3ad41f493e3031a06641e483cd079607ac3f48d551bea34e470d81c69aab15dc1f48d4f1a9235543e89141110a071c1b785770fa245049e08eed0fee0fd42cd80b5245e1e5c7738fbb1dee397c9c087ad0a1a1fd47bd87e504f60bac7ef4eb5a2be1f9c27283f5033248f405d93e3079a1fa48d491811d6a1fdc04992eaa4d350ac7194fbda2be1f9c3f08e4ca7c706341e493c127c60fa466f8fbd0b1e071a7dec1cb1cd14f8e1e493c127c6072c73453e3952a29243f49007146238f455283c919be3ad43fb89ff1c0e41ec0c6819922be266c3f38c8d079a4f049f1858f1f7a2ab40e38e210392467c0e881eb039e07340ac81551e660fb4742937b15aa2c2c8498f4718fa1f448bd917d211241dc74a8a0923a628f47528aa11e623d14a218b5922da166c4b490cb253e025c04c8e3328d6288451c9169153a42c4855901524d21e5c9218fbb1dc61c5462e91a51d12524460b827b05d643647f38327198645627f3c0b5067e33047f35269a1961fe413d82eb24d14bae8af87e7247a13ac3fc827b1dc949a63fc90f52216041c865830b20214f8e66f818d07d6163c0e34fbd87924f0473450078a96401a7f4c885228134fe5ac8d3e9cd31fb43e891fc9d6b1fa48af87e70e3211b490152dd8fd607ac87753078fde13742e291409fd71fbc0f5920ea5471ffc1bb92a2a00b40148d083c09a171c4468552d38be243229c1cecf0c8a0ef29e7c11f02a54b960c292e4a35f46bc7da93ce9c2b38547a44e67947251ac5105459a8b21fa2873c44908be191c8734e8f8ffe0dbc2ed8e8f22ca44e2869c2cd21a53c1681382cd1e0947063fa8041045a47027f9cff30fc9347668e80ba9aaf42c48578aad205e40046ab53a98fca11a49d4531b9f8e0722968c27120214cfe77393de9cb300f472c5493a9261fd28afc7eb0102457a8cad05b232a3e7a8afd15f0ffe4cfc3fc82c90fd6457c96887ef03e64c6c75b933f0ff2040c73381ab20b54c6e3f5808122be1ffc99f87f905924c6c3f5915f25a21fbc99f87f902061fa49c18e6703e6443c8ec90f525a60ee43fb8f951fd606ac74f8e38a6371fac96887ef267e1fe408187e927064f0498d52d1a67e1fe407e915f0ffe4cfc3fc82c925a21fac0f787ed03ee1fa498387f70e321f447295307a67e4b4a69ad1391a6a416a968c7d1267e1fe407e92d122be1ffc99f87f90fd60b2498352d1a67e1fe407e92d10fd1491613d8ea124894b463f5915f0ffe0f249e0933f25a23bb43fb515f8fd602048af933f0ff216743f781030fd21fac0fb8f5f22be4b743bf859d0fd23ad499f87f90fde040c17e87eb03ee39a47f48fbd1cce4f8c93492eb0f264902734d33f0ff21fbc08187eb1cce39a475b4eb5a2be105c96ed33f0ff2457c3f581f70b3a1fbc08187e91ebe4cfc3fc915f05fa1fac0fb92dd084216743f781030fd23fa49f152dd8fd6457c0fb933f0ff216743f78103255e4f043e587eb267e1fe408187ed25ba527a9f1cee307324f8c3fb501b9e363c2c1c7901aa2bf1fac8af81f3231934ae6958eb49d0b3a1475a4eb9828a051c750515f8b424cfc3fc87eb01fa1fa42ce87ef27061f2c907877f0f35419e15d9196a7531f9428693a89d93167c3f74cd399a643aa837cb872169426651e943aa3a7282471653e1856e4f829bcd3790ffd435616690d4a2c31e0c3cc50b59e7642d299fc7cf267d51fe5188a2f269e51fa8b2d02722c94cfe3f58081267e1fac8b091d30ffe0f240fb903d21320d849dd5099a1321fac8b091d30ffe0f240fb903d1d6e3c9c83787e91fd24cfc7ff8ec920ce10848af8f2b20b61fd4813845323523544204817d1d7239743fb9249242a3b3c7ef8cfb1ce61f92924d02722ca43c28afd0990fd645840fb91d30ffe0f248af8eb70b3606ac07d8e66a1331fac8b091d30ffe0f2484c92490fd942663f5916123a61ffc1e481f7207a4cfc84c838f2351426699f91d30ffe426416087eb22c20f240fb903d1d6e41bc21091a90812489a84cc7eb22c2474c3ff83c920ce416c3f581f70792426475b506f8fd645848e987ff079207dc99f906705e60c0c837905b01024f4475b506fa04e215c83753d182fa4f4284cc1b3017603ec3f785bd2951489e3f5922702fa37c2913c7ff056e0f8482d533f8fd602043f5916103ee474c3ff83c91d6e1fa488881ab267e47642bb9112a67f1fac8b081f723a61ffc1e48eb702f21fa499f903d22220f7c9dd8421035605f40bf8fe92272341c83387eb0582489c84c8df127ce450487d91df097e38e299fc7eb22c2474c3ff83c903ee3adc68382f3060605f46f84ec9a3a61ffc1b787eb0102)) (q (ReplayFast.packedGroup 6 0x4dba86ccee321b23a848b287f899770f249e08f910f2d39a61e493c10f2e39a47c887f69cd34f041e48ec327c639a48f782269cd30f248af87e71fc61dfc9e087971dc6470476193e3079a05c40b582131f221fa42cd858f1cd248ec679929723fa02ec8068f93245a47cc65d8d171f0a40443f282751fbd47062ed8ec29cd30f3491790c503264a2c8274cdfa66a1c443f4522da45a1fb2880d24f0fd13b0e76194a922020dbc66f87f707924f048af87e71cd21fe48fe87ed1fc61dfc76193e3079a3f1c2e08fdd0f5a3e4c7bd912b204e47043f2928b2841337e1e493c11dda1fa2734c7e91d8639a466f8fbb1f8e52a266fcec31fba52a2734d3c1079239a27ddc5770fda3eec88093c107923bb43fb836f04f63b0c9f183cd07963fa48a08cdf1dc60f14774900d27ea352c86591ae9dd34f041e4915f1dda1fdc7dd827b22020dbc1e583cd27c63b0c7f4914119be3b8c1e287ed1a9e3ba47da919f19923e4c3bf8fe299931fdc3f38fb9199237c41758d211fbe48fa66fd3c10f2d3eee9e083c91f7544061e493c10fd23eec76183c929523f747e385c12202071c2de93e30fda0f343f4937327ea337c1e58ee91e1e38649e08eed0fee09ec81882c91f2a4c948d483b525ae354a880c7e907923b0c88094a91e1e386450b8b0b27823bb43fb8b930b3609ec9a04e199c323f8a9a0c5bd15aa17045568a490792457c4cd83cd0fce0f849bd917d1d2a50bc1ef83cb0fda1fa4a3f8a3d1d4a2a545508f311e8a510c94f89691c663a4c50f8a3922d22a7485890ab202a2d54a188aa51e663d1c83b8e8322d642245ac916d1a7e426c2bb8fdd1f8e4f8c9e08fbb152a0fb463e83e107be0fa41f587ed155a0f2464683cd079631749a08df12196413c0e480b9017639c46588cbf19ae37d46a98391019e0344a2b83c4a6831fb43f4947f14923a148bd8ad519ee4fd490c9341171251ac7a4902f215a428c9d38e1716de50b48c04f0fa2023b0c1e4915f0fce52a42de8ad50fda17045568fdd1f8e285c7428b0b27c6266c64683cd07964f0478783ed07be0f8463e937b22f645f474a942f1a8a33dc9fa87e914923bb42bb947f28621fdc5c9859b147a3a0c90c934112d22a54752916b14124a7c7198aa51542422450f946b1e663cc451c8f491e8e3d148b4902f20ee510c54e90af215a2d6469f90ab214645b484d8b89202a4e9c70b8b5516de50b47dd8c5d230334ac7448df523ba056c2878715228d351676183c9295217041f083df07d23b3c2de8fdd1f8e4f8c1e683cb278237c43f485770126413c0e48e9f1ce2335c6fa8d45201a3ba48c08d49078a1c448a34d458efe46d46a293ff07893c3e43f91011d860f248af87e729523f747e385c1038e16f456a87ed155a285c58593e313360f341e593c10b3640c44b48a9518fa4a7c909928b26e63c3c83d937b27ea3a548b58e331dd250bc8448e9318a6287c51f943b154a3ccc7a390770fd229247768ea50fee2e4c55092191e623d14a218b5922da4d04a358e8722d22a748589399215640bc80a90ad214645d29ccd29f22be1f9c945937b1c66266ca3587e90fda4f047a493990e2a1e5a9a0c7e914024aac9a0852b0e2a46048a3517596aa34fc5c4909b07923234742917b079a4e9c70b8b6f22ea50b4a5551758e624cd2a16cb8528da3acca168b81241645d2880cfe31d861ec4a544ec3a2be1f9c27587f909ca0b2491e83cd1d8609ec88080bb01263b92880d15f0fce48f476184eb0ff20b241e6910121964e1482751018ff20bac85b5385a2be1f9c27280850fd21f94286923d09d61fe41649385016e44043f693e32502386c0bc83e1038646340a483c922be1f9c27587f905924f047ca8e5f0f2d3b0e1e493c10fee3bb43f450b7a16e1fe288cd1190fe944061e493c123f9446688c9101045e3b9c7bc51c78fce119c8e354998fce369c6d5848725f54f8e1e493c10fa21e5c3e893e3031a457c3f383cd29321fdc7618e4d1f8e16f43f68ef70efe1eb48a58d330ff213ac7bd912b0fea1dd41b694631f723e1495e87e49a670b24a4c87f71a6609ec0c68ec31c9a3f1c2de93e30fa23bdc3bf914b0fda1fa438581eb0b823b8c0cb819922be1f9c1e683cb25ae43641e28ce726063b241f08ceb247a13ac2728d1d196933ae3f38fb90fee09ec7718f85220e1f9471f856119d643dc7c482eb045a37c43fa8cc9019e333c06881c91e9632c47738cc11d72515c70381391ad933ae3f28ce71a9a32f46758d211bea37c4008914d019e3d2c6588cc110013b263fb87e71f2a07140e38ec91966335494593731f72035469082eb1fce3f7c91e923ea5af1fdc13d915f0fce0f341f481c525ae4bac94593731f7234841758f851fbe1f92761c5770fd1526638c87e89c9b0f243e8819922be1f9c1e693c11cd21fb40f58e4d228252643fc923d04f60b2487a8cb5017634448654e698fa247f2699d3c107923eec3f44fbd8fda19cc7c3867d1ade4bea9f1c3c927821fa47dd93e2a4db460493653e3a7820f241e593e30fd21f447de8545230237d470892250f2d3ef69e083c922be1f9c3f487d11dda1fdc7de83cb27c634cc7348577031a17046a78ec3078a4e0413d87f50ff213aca418ef69d871fa41e58ee30722451c7618df50ef2384475f4d4f9a9e34946fa4fbda7820f241e593e30fd2) (ReplayFast.packedGroup 6 0x4f8c8a493911a8e007c05c90cb04a20edc87b51919ffa4b148af87e710fe3da43fb93e31b623f8c8c88ee3072240fc77d51918b3621fc7fe92c522be1f9c7b487f704f60b248c887e5023a20549be8fdf2292094486580b925f3007c00e8faca32331747429191191a4be42ce8c7d22f639cc6298e8927c61fa443f90f50fea3ff4962915f0fce3da43fb827b059244e47ff8ff51f361f44232903f089a442438a915b1b2237bc96d8f7d0a4a37ac3f68179278a42c401180211f594f167be87ed22be1f9c23293c521ce3adc0f59306a16343d45af87f50fd2457c3f3846525f221fc81f858f27c63ff49628f690fee09ec164844d22b64b6c9b38aad152a292450b899b0b3625a494f8e8d1d2a50bca188aa51e6616747fa8f9b22121c546f78f7d15aa3d1c6f692891412287c51f8ea515423cc47a28e1f16ae2dc46d88fe30fda51fc51c9169153a42c48558e1d16a62db45c5907b212642348b7909b02f244e472f93e50fa23064a3990b722162c2c91e8e41202a52a40ca8b4f1f8e2da40e4939f0126302490586a90d4e43cc7ce8fee9ce74f8c3f4887f1ffa4b148af87e71ed21fdc13d82c90b3a44e46d883b31ce61f9481f87151ede4be450b919122be266c2cd89690b1e4a7c7468e950fd21f9c43f8ffd258a3da43fb827b27c636c473987e5207e1c542328ded2512282450f90f50fea0b24226915b25b637ac29293672212364454a8a49285e50c4552907b155a3ccc849859d22723ffc7fa8f9b1d0a323463e917b1fc631745af8b930fa231547be8e890fda2b54a3f8f47147a42347528aa11e623d1470f9171267a2c2c98394431a7e426c8788cdd1d022d4c51c8e2f16da45a4a358b8b153a3d2497190e7216240bc60c90ab215a405485193a7213e41ba873d15f0fce11943fa84eb21ce4e247c291b3091e358476d88030f9218f43bd8f87292539ce08e9447a00a3f7a720cb5f152a29248af899b253e3a3474a942f28622a9483d8f3321263d1c8468f451c3e45c43fa92c50fd21f9c7b48b930fee3adc7e7808b102a413c9058e410fca48647498465207e287c9e287151832511a99ec1eb02124cf29dfd46d1e7642d4a248c19210e490c9df50f1a5f2285c8c8915f1336166c4b4858f253e3a3474a93e31ffa36c49558a09143e43d45af8a95149250bca188aa520f62ab479990930b3a3fd47cd8f7d15aa3d1c84687e91fc61fb4a3f8a3d1d4a2a847988f451c3e45c40bc8c5d1d0a323463e917b18aa3a2443f87f5258a1f9c7b487f704f60b2489c8fff17264524802923321ee3f7c8788e3f0fca36d471c8e73089a382404590ff22b63adc8d392db03d637ac58590e12242511c4458c18a5f31fa443f8ffd258a457c3f38f690fee09ec16493e31b621f4408d811f06de493c3f2913908023b8c38a8ea108ca164c3b3859f078a4be47b7814b028205a40b79109236a47ac7be926d22921fb46a6817921ee32dc7e381bb264532de0e48cb722954c4e40a8eb6a1eb0b0c9f1836d0b3a44e28c8d19105864f8c1b6859d22714b0e2ce90baa3231fd48c8915f0fce13ac3e892c310fe408a961cffd27c6457c96187e90fce4b1481e8eb702fe3f748a4838f08421dfc20587ed1e32411c2508f8721ea1fdc9898f68a1eb43d4164915f0fce13ac3e8906910fe1a946979140a2934f8c7fe8db11fc637d2961c7e709d648ec3f450f5a7c6457c3f384eb0fa2042443f923b204645047ee8eb6a32346448af87e6a32321fc8c8923d05923ff496290f51ed21fda87ac27b21e946467fe92c51ed21fdc8c8947384f60b2482451918fa2408c9f187e922823f7491d8eb69b6334b42ce9390a04707c40fa9022a59f4a6422392f49a4f349c3f44ffd8fa216747fe87e905924f8c7fa85770b363c9c88b9305109248f408487ed0b7a45027fec7e901021f9c04287e508ca392416493e310fe1674286903f27224f94771836d209e1fd42268f5d1ffa1fdc6da827b05d63eb48788d1927124b3a7dbc36f27214ede9db87e6a60b4c1488b52cf84c2097c88551b1a0ea428c8d85323a28248f405b4fe3a7c60f7c2ce8ff4997707c47e453e38fa24f8a734d2c51c9239c28e0c50d1d3e01f43f24cdf8fca021474f4e99a61a3a62761c7e7091a441279fcf3f0fcd4f8e9f183c922be4f047618cdf238239a410e8cbb0f2e3f8c7719323259e3a847678fb71f0a44dc88387e51c9236c43f491910aba35cca3992c30fda16f48a454739d8639a410e83c919be32ec3fc93c122be4c8ca3991c10f2e3b8c9678fb71f0a1f943f48eed0fee3f8c95e93531a763e6c3bf821527c60f2c7aa8e4f1bea3df477090c320193ede1e4915f0fce32ec7f191c127821e5c7618cdf1cd208749918ea11d9e44bc6e28fb70efe08549f191e5079232ec3fc8cdf1d8647049e087971dc639a410e9323259e19f43fa8f590fee3bb43f453238792457c3f391c126461f947c28fe30efe3b0c734821527c60f349e0858f252e4a2c8fe922ca64739a4761810519be0fa41e48fe30efe4f043cb8ee3042a08749f180850b1e4c8c94b91a90efa1fa43f6900d1f263bb485f815d02ae1fdc13a91d099773b0c0848e699cd20fac1fa91c11d86337c1e493c10f2e3b8c65d87f721b2084c3f49165078a0f247f1877f278247049f183cb0b1e4a5c8fe923b201a4c8c6a75165a2ca))))) (q (q (q (ReplayFast.packedGroup 6 0x36043f64d279a4e1fa2a4bd4970ffd34c66d28d30a5e71dfc3ce4fbd8efa0e64771879a9ceb1fac0bf8e74a4ef49dc3f55331a2be4cc26c0c5171b01527e3e7949ea08b41143f54cbb99761faa9e9c2ef27a53b7e76f87f8a80350043f5510ba2161fe2a50ccf329414b2698592c89a37346c2d14d319b5234c27b8c59d1a354f9e3ff82cd20a9458e10285bd22254d863fa8b5f26864d828b3d04f23d14c667678cb49a6334c498c87e6a04f409c8b387f89d431cc4750536d9d1245ec9b691629ccf3cc484b8aad153a40047339168a0b33cac82d87f520b24ff2a20ce932882355aa47c7370e1e1e7a67fc17919fd434e438853aa1430f7c85051198fde080c88953499e763ac487e9348a3271d5433c9192a7734ee490753e3a7c650040c083d11e35349e38a8d26a95b4894a568df6a81f503c3fb4d6f8aaa35ba79ad0a31e6a4ab456a4faf9f5e4462782c7e708da476a9bdc59f1a35431e3f3846d220949dea0091170fda05fc3be9276a90f1f9c7b59104a39f19d433f92b6a69f4d3c3f452e98fee2e4c97452ab8fda4aac8e7946b290d4c664c191e313013d6e3f781091eb54f8e88b884d1ce1346e68d87eaa8a32d5c5a78b7128a152a65b78b6d27e62d3a7dbcfb70ffd3ff63c28f18a33b1fe433e8fe09a37166c2c78d1b233a1ffc7fe87f922be1f9c2758fe929524f8c7ee8eb724761fa27a6c2ef084146763ff8ffd0fc21fe268dc7ff1ffa1fe43f08a951a36174c3ff8ffd0ff23fa48af87e709d64f8c58590230b7a17142e187ed15aa1fa4524923b28024b147b487f71726467450b8f4d1ffe4c64863836d0fe9431e3f387f91ef63f443d690c70f3641749bd8f6aa6331f9c3fc8ed121da44ac6cd87ad0d3e1e6c3ce8dc71e4a1f9482e8f6b257a4dee223853a9e9b32343fc924313361f9c94f903512d2305c63e87ff222244e41ee8f4d059a0b047428ed121da44ac3fa8b5f26f645ec32286470f5a1ee434f8c5d0f361e7462a870b0e2a3c94744928908ba15748098a31263146763f3811f0fca119488291b306de123c8ce91c49a371ffc7fe87f91fd2457c3f384eb29513fa62ee85d90baa176c3f5915f0fce3fa42ce859b0ffe3ff49f187f91a36086c10c81f503d61fa43f6923b1e0a1fdc869948f27ce1fd47bd869b0d461a8434f93b11ee2394c6e38f250e221f9482e855d207604947de92f3239a14ec1e084471c9e38947b553e78ffe4f8c984548f8fd61fa491d87ff27c607ac10d915f0fce445c0bf9047291e1fd416693051e55523e3f587f903ea1fa40f587ed22be3dec34f93b11ca6523c2ae8f24a1a71fac3f4923b03d61fb40fa87f90ffe457c3f392c50a1a445c3f2817f21a6411c3fa8f7b0d3e4ec472985611e493c163fc87ff22be1f9c7b48f05258a4c1482d50358ffe0adc81a4d1b8ff21fac3ff93e322be1f9c68d92c526121fd47bd87e92476407c75b87ed02fe373c7e8869f291e4f9c81b85410a7e19f48678f730c8e3db4223853b1aba149489085e91bed346e3f587ff27c63c9c91d87e89fd33fa42ce87fe9c6b1fe408490491c6a346c77e5251a4a21fb27f4c7eb0bba3fa40fa81eb0fda394c3f58ffd0ff21fa49f185dd1dc63a3a7f4c7eb1ffa1fe49f185dd1fd244043f48e8f8e22167474751018fd6457c3f385d92202176c3f593e31e4e48ec3f44fe98fd6176477193e30bb61fa4927d15f0fce1fac91d924f1e4d46763ba9314a05716a43f653c98fda4ab486f9098a7371fac3f4939b0e3250049e487eca64f0e64993545d88da1fa2781c2ff1be142960bf8fd6a78f1fd45af9367278d38568be8e95285e28f47528a09143e28e48b48aa3212e2a7c817929f1c294266569917d1d2a50bc84c8a3d1d4a2a9c5048a1f147245a455190951e8e41dc7418f3d21122a7484b8f4528862d648b68d3f155a4a7c8f08e33214941166f8935b208946b68d687e91d7e39467288dd11e0541160c29044a217442c41c8e34a91352248ae4d779ae635dc89853b9a782105c9dc535f8ff209ec9af50a9a14642a4a2e4ea398363a8c8158c5d233a4c5a9b4c48726d149b6803926ca5874b0c3f35191877232d29c9cda525f54b0e81b9106a8035004793518ba31639ea9e4d1430b561e6a7fecffd27921fa48af92c3023e1f949c98189032a0b243e89191017202ec0a1923d021221fc7f4931b228146469618ffd0fd2464443f939b22914b0e7fe915f0fce4644962887f25863da48a452c3a7c616747fe92c523224f240ca915f0fce166c2c793910fa2062443f92c31ffe3d4c1b68b5f18ba3f8c77d8db118fa25a450b899b152a29243f482c9017202ec773923d020e03dc08483230656456c81194a91616301c60c8c8d1f8e16f47b481c90fda2b543fb8b93236e32c472f8dfb28fe0bac17a8d2b207e37c49bd8e989ea71fa41648f530fee0be417582f5245e432c6858711247a042405c846508c211743cd94a9260e3b9c3f28fc70b861eac8ad803d03921cd43fa852726414526049809b243a1fda9e4c2c90fa24f8c9e4859b0b3a452482d53c99ffa20543f280810fce39248c892c527c6167477d9391209e0db417587f527921fda77dc59d27c9452675b8fdd036602ec91e8109295146469f192c31ffa1fa48af87e710fe4644388859b258a3da43fb8e3908ca1f949be859d0592205408e827b1c7e) (q (ReplayFast.packedGroup 6 0x6ac75b8085273e1f926c6c7ed0fba1cdc39c9207227a15246c64f538e223d4aa43d3c124434294717c17f262549de93b8e2f2441492e9259220a0fb49dc83e509da4ee4272a20d2772881457e8af94869a4f349c9104e67a4ee399a955d2772555431e8af90c6a39f457c8e751e3a3c648826bbd15f1aed4da69b49220a64f4c9c9105499a2be5262761d15f1d8544de8af9136a587457c9614f3fa2be3cfa916d22d2441385693b8e149d6b3ad491052fba2be4bea9e4d2772792488284cd2772131494692892209aaf49dc6ab546ba4ee51aa749d2771d253a5693b8e94a51b4a349104f43a2be3d0a88fd15f223d50468af9410a7f34fe491053c3a2be4f0a7bbd15f1eed4f5e9eb9220a08f411c91051dba2be476a95bd15f256d391e8af8e469c8b3914910520ba2be4bea882d15f220947e68fc9220a5374a6c910505da0ba4882956d2ad244148c68af92309b8f457c6e351b3a2be46ca81fd03f244136066c092209d8b457c76251f1a2be47c28f2d1e52441481e90392209f3b3e7491051c9a2be47228fdd1fb24414a4e93b9292a11749dc8455029a4ee40a29cfd03f24413e367c69220a06f40dc9104e419c8a48827e0cfc124413ee67dc92209f0b457c7c24fdb9fb648827b1cf6324413d5e7ab92209edb3db49104f6b9ed648827aecf5d24413da67b492209e83457c7a04f0da2be3c32791cf2324413c968af8f24a16f1184910547388ba4882846d15f226d398e7319220a263457c8984e1d89d24882873c46d244142c62329220a78b138c9104deb891a48827bec4df24414b6e27392209b2313ac91050f589824882739c4e524414c8643b9220a60f123c9104d0b8916488274cc4a9244137ee25292209963127c91051b7897648827e3c4bd244150062539220a50f12849104fa7a2be3e9a883d15f220d406e8af9104a207457c8815349a5c64d228f7c7cf23dd527691087f9091a121ca4e9368a14b42943f55393a2be36a49c95355a44248f49aa520598324ba2782d02726c6416a99bd3372441493691087e90e2611b471c53f19f0e4fc2a2ecfe9223149569108e3f08da49529e7c16d279d4dee0be8eb69a5f34bc895502b83ea4e6a8a1c1d522654e6e084931a9e0710847a68f029caf395c3fa514582124c6a93ad15f24423924827927522613e7e7cd87f9059245241f081bb0176413c1768f9f061e508a7eec7f90fae3dca818c7cf0ff149de8af899aa443457c3f350179d163fda663c03d017137666ec931c99fb33f466353b383f24c6a925c6470c7a3db2811c1eb0fd5471e8f98fde9d7b10341cc8f4ca49f1a846f04e9f8a1a156c3f29133010a05fc74f51418e9e1f227e4c7eb03d63f2440a901e9edf1fac3f48f6f2282493c3f781eb1d7a085c8e387ed2046224472951c7a38e1fdc771871124961fd434293b29d7b1fac3f48f6f2476493c8a087ef03d63af480b93b38f1a457c3f387ed0e7222449d9912b238a1a7c250922125f5405e3f59141249e1fbc0f587ed1122408c7294f6fa2821fbc3fc924f0fd607ac3f690230fd222443be93b30f35419e3fc904920ce442a9d9c77d0fde04248e387f722be1f9c3f587370e7222449e08ee302da1c4491d827b222a4bf478593b308520dac0a88f6f202e49da8a0d24f0fd645040f59030a2831fa44488577228216f43f6524f8fd6224492787e90aee45047ee87eb247639528a0cfe92281493e3f787e902da22448af87e7278250643f284651de6441492791f91e7e1fb2927d3c10fd648ec80f50238fd2457c3f5873911224f043c787952476408c7949419249e4b143f291d90aee1fbc9db9145203e1fb28a2cf850fce1fa423291450ff246cc25385a922324832811c7eb0fd222440fa87ef0aee408a8e3d15f0fce1fac44893c1238e1fbc9cd87950fd211b42bb91072282493c8a181f120554e6e8e3889127821fa43f7915f0fce1fac91d8577273645028e3d1c722be1f9c3f5889126f64b147b487e90aee1c64a2e879b0efe49347f587eca8bb1fac9bd87e922be1f9c9628f690aee4764a2e91b30236048439c88910f1e07d49db87f91e0a190c9028ecf0fea0dcc889901b077e081494353b783ea3bca9bdc7eb26f607d4794923b0fd14dee44893c122be1f9c9bd87e508ce3e149db8e4928021fb43f487190f3616bc901537ba2be1f9c3f5808528021fb43f4871908da1e6c88385af2405471e8af87eb11224f048e387e5023e1fa438c8f431c92488ca0087ed26f61fbc71d8e529d533a947548a4b21be28e2a0ac7a3282a431498d515b817220e405e525da09e4972a51d3a729454e0e9c187cf1f7936c63fc86411ec1375e71c8dd71e293cd68ec857722294ca68af87e71c92122c99450a9a3b246b2715c7e90a1238aa83ece3d22fa3a547198e931c5a28f47528aa720fa288451c9169154642547a390771d063cf48448f49205e2a7c84b8f4528862d648b68d3f288242a484ed07d1e9240bc856909d20022ab2678ccf119ee01e4917535f8e324d7c3fb4e2f9c5e51ac7a4902f215a3cd2670c1c119c2071277dc7ed0efa394c2ae913c9fc743148864f539ea64c6a81cd0eb1a1a40e27a9d0c50f454526084931b9fd244329d5c23705fe4eaa880d2bd0fed502e3fc82c528153a3e4ff8139140135766e68dd3251138965aa94a8a39b1fb42e493949b03) (ReplayFast.packedGroup 6 0x403473450bf9b52369496187ed02f239a47a150c7a80244c27d0cf710fde1fa487387191f42431c72490bf0fda3cfc74f904703ea1faa823c7ef247a1fb43c18e0d228a4fac8238fa50f961e8c98787ea9f4b1ffc7d29352a17f07e40f69144a18f3e847b887ef0fd2439c8638d61247a42fa7d0c7e90e323dc43f78fa12802372c3f6879903f24f047b393ad218e48f481153ad9a163f243f24fa18fd21c647b887ef21ce441c898923d1c924c847b390c521fe1e643ff93c1059202ec0dd905a9b1700f46c58fa09fa73f4c7cb8fa11dce203c049809b2196412c676921d046e1aeca0193c11dd93d9e7b88f91021236946d6911523b21fa47b490e71ece408c28787ed275a45846b094891cf53d9e8ec8f669a2f4f0480f536fa0561faa9d1d3a31b96364274fd4011d3d3e960dd8fa4a01340243f54d4f9ee207b40bc9467209a48f4810901aa3a31fac1e48fc8a17f1fb40f681f926354a5e50b9440a377287c5108a17237651aa806cf710fde07d46d28da902fe05e43f692c327d63ff2854cda51b5a3b6c3c28e491ee21fbc0fa932321524fac6f087d523de3ada71bd107247a44326c8c7f9231648f46c887ef1c6e1fb40fc81eb221938de38c87cf1c6d430e92b8df09dc316843ff4e9fa1ce36a46d292a52585408e81193b2a54b4c8489851ef87921ffa7eec6451fb939ce91e8e73221d37167b89112a2034fc495e8f85283644043f252bda04e4d8c89c4f559f5239869858798a317439c8834ddd9bba462c7305335a7824cd49858fa8a45b1f3c3cd5357943e28fa9acca3d1d49421e79d9086a7973894a2893cb26b14fcea009128a2e346dc89e516da2da45c49f98b56a3fb080c8a24eed8fd24bce3f58fa99f521fe49798f711dda3bcc8fe93569f533bb49798f710f3a4ec48629112a39f47ec8e7937724fe1f92979cf710fdd3e9e72480851b1a3e9a7f4cb8128924db2776c7eb1dda3fa491e92f31f521ffc7b887ef042e483c6f5908d04221e7470485950efa1fb40bc928b24593fa67b88fe8a8cf1fbc0f592ae9fd31fbc3ce91fd26ae3f8a776cf710fde1e747768fe903d61df43f64eed9ee21fbc9798eed0ff24b6c9d8920e9ddb3ea43ff8f710fde3bb43fb879d25e6519c7aa8217241e47243f292bd1ef637148f74f558f3a3d543be87ec9eab3dc43f781eb255d519e7b887ef0f3a3fa40f5877d0fd93fa67b887ef02123f8a8f7c7f91ee21fbc9d891ef0d3e52748f2908c9c9f39247488e38a04347647348e389b6b36d48104fa98b423ea472787f925e63fa490793b10fd5393e3cb8ee31f5205ac0b88fe91c9e476477687f704f622042d087eb28ce3d54084870b0e2a45149d98fe3040a4a9474f853a9eab3ea43f581eb23fa1fb2a33c1090fee3b9c99f8cef05d6519c3f28cc523de4ec48a254678fee02147ef91f322b5393e0b68fa8a587439c9615165836a2ab266cc40719b23c6a86ccf150fd946b63f490e723593ea67b887ee9d1f28044ff8e8f1f51506e8739106a6a70b2405d4dd98fea412c6ec90e29fdf1fb43f78d01246e08147f74cfd99fa4d4a8a5cfff0dea1bdc8a587f4a7871fe49e18f0d25b65004a4e4cfd99fa3ffc44093e699fb1fa438c87f70e223ffc3fa8701227233f4a0d91d921b133f67ff87f50e0207d40f593910ff2305c96d89690e023ffc88887e90e16433c70386f71d7e1c543f68d010ffe3dc45868a490e321fdc77185390a6a285c88490b1236e1f9478f91bd07ba1c543f686f71a021c0438592890e321fdc6468cfd0efa490c9768a952791506e5af8f71161a07ac5698a490fd21fb486f8e3d1d064ab48be8e9526a61c54385928923a628f47528aa71e7a422450487f50dee3afc29c8a17143e28e48b48aa3212a3d1c83b91710e321fdc7718d01221242c43f290cf1c0e1c445c98fff1e3e46f438087ff2836444489c8f71161a07ac56987ed14921fa40fa8c8d27221fe460b9165078a34ec78d8e4f1bea33f4919877d24861f1c2e48a95155a519a9a9c1eb0fda07d43be879aa2971ffc1619138a64748f488751ab83d646aa69ed0b10fca439c3fb8e3f0e021fd404290e9024a08b437e82791ffe3f6c1e2913b1a9a34f265bc78d227d3c267848eeca66b4f0499a8f0991261e6267ecc7d1d0a45ec3ff8e89257a1bfc62e525b9be24d6c92d53f58f8e223c3df51518fd61fb40bc81f9203e45449fa8cfc9a7b1c043fa90b10fca439c3fb822d007a495469e8f08a3d748f49d950e182d6081c88a50ff8f3222443cd5161a2c2224471b4d61a80244c29c4cfc121c5421e75890fd210d41be6048c07061e490c3fc4f759f0a1f92804d35b2011523ea478f749e2f1fb481b8df3208244c29aec03b1fa542d6a358f4899bf143466f5087a10e42d2676c7f91aca33b49ae537f9c7e42c487387e50fee09ec7c750b5a16a4dfc85951f1a16247c2a05c2f928153e8e04d90cb1f460b0417f8f16998f0b346634e51a1ce3942740c5f90c063db27aec44d1eb93e7e0fa8f9ea7e3500494391fb27e133763fa84470bfe4e92878cecf284a4122775c74d0e9e4f5a7fec7ed28023ff26bfcd7f1dd54cf67e8905c9fdf4bfc88952e5a222341c1e28df126b64b948da4fcd8fd63f5c75b8815273e1f926c6d0b10fc93d4e6c893ef0fba3d4c3c793c10e2215ec3f5931b040a07e47228d8d1f9a))) (q (q (ReplayFast.packedGroup 6 0x4f043e58cfd0e2231743c28d611e7e392491e9321222e25a49628d87182e1fbc0f5871118ba1c2c9448b0d1b5a36948d38d31222a3cd40b691ab142e375484c944e9b0f4b144b487eb1ee22c3452487e9152a36b46d291a71c1a4f7c99f91151e6a052c29d9109142e1d746c38def234a1f24744869b18324f22821c7eb0fd245843888fa127823dc43f78ee30e6e1f2c3c2940127461fdc70691f524ea33f40f58efb227a358479f85410ab6155c680923d2642410c3a6869b0f8e1fe47c08de504f64cfc785853aa4eb1fac75b8fd71c9220546c69130a10b1fac3ff8f710fde4e8c3fb8e0d03ea421493a87f91f9e042477e90b8a4eb1fac7b887ef03ea1e143f4940124ea3adc8fa82052056529491e931aa94b1f546d28dad1db64e8c3fb8f7b294a4bc298dc7eb1ee21fbc0fa931aa10b1fac7b887ef03ea1e143f494010ffe38346d28dad27820f4c84287f91db61f548948eaf25e248f496d8f7d1c3a3d7c8658f4f225a48ac6cb8f9b0ea249d479191e91dce1fd438093b327d644f48fa92e125ea47fc0e152759c1a369404292749e9f48f47068da51e9e49fc93acd8d24e94bc63fc87d51b4a36b476d94011c1a36a476892fb1f0a3dec813868b1c921f943fa803d25e13abe3ff90850ff21f546d28dad1db61faca0093a30fee36a4757923d25f63d047c28f7b1c9238fc3f287f5023e43a2757c7eb1ee21fbc0fa93d4a10b1fac7b887ef03ea421491e910f02da1fac7b887ef03ea421491e93b3221a1ffc3f4878528024fac89e85410a923b547578e0d27be0f4c88791d9267e3e5c05791f51dfa470429d8f710fde1fa496490469f2f383486587e9245e3e5c72487e521623582757c5a10ffd42166d28da924164214a008eaf1cd23e143f24eaf8fd63dc43f78785280247d4102902a9cd339249d187f705f21fac7b887ef07a207d43f48e71023a39a48ec857b04f60e64a234e698fd63dc43f781f51c9239c473493a30fee0be41e98e0d1d5e38e47718ee11faa4dbc08490cb0066007c00a801d03fe08046b28fad1f12455c65e8ce29d5f1fac7b887ef03ea3924738811f1cd21fa43ff8e0d1b4a36b48588eaf22ba3f549b78d3d092a3b9c102917f0a7649c47fe93019b1239d2757c5a10ffd42163f58f710fde07e481552c38fd63dc43f792c3210a04243f587e91ee24b0c842923d0fde07ac6d28da925f6392480f93c11d5e1e0c7aa4eaf8fd63dc496187ef210a48f46d48da525f639240f594011f0a1f9480f83d3247a3dc43f787ff1c1a35e481393630fea3abc8659300a10b1fbc0f593b2a5871fac7b887ef04061fa4a0087ff27461fdc70692c30a821524842916126163ea438a855d0ab6155c89893c11e7e3b54724923d264244540b68e1f267e09ec3b5853b24e2396ca068d6519da0bd4a0192170d7e485270fc7eb1ee22c3454a8a490fd2437c698917d1d2a4b0c2a490850ffe458438a928923a628f47528aa114121fbca00855d22623cfc990929f12d238cc73382030e2248f488a816d252e4244a218ad3215640547128e3d154a42548478e1f1a7e41ec79e908922da285ca358f49205e05c48708e490a823b549858fa90f06323463d93a317261fdc6d68da50ff2305c7be8e1d0ed63b4c55690ad21463b6c9d39129225a41e46cb8b792532093c12c8ee720223c8a842c7eb0fd24b0c2a58f710fde50043ff93a30fee36946d48dad03ea4ac491e93930fca1e0c79f920b0aba392484287f90fb61e8c9e087371e5240ec68081251c2237d49dd8edb22523c6c12b9152a10b1fac7b887ef03ea3dc48fe87ee9af31fe43ea8ed0a72750047c25301807a02e2961c78528021fac3f491f7227a3dc43f782030ffe4e8c6d28da9258607d49588dc527d6482c7c291071c9239a43f28e3f1caa3adc97f9301083a4c2ca0787f526c61edc91552c38fd63dc45868a9514921fa486f8e3d154a41ec5698f3d211250049768aad1e663d1c83b916d227e47dc89e87ef040631ec3ff93a317261fdc698917d1d2a36b46d291a71c1a32347aa91612782224439b87110e1631749448f2d23a6282451e8ea515423cc47a294431a7e390496292c31caa33f42d08969253e38cc8dd946b23c240547128b5517164b8c9c9923d1af244548708f3502da05c48848a17216251cc85b8f490fca40bc092811d215a35048518b85274e51b48428b811c4e172c9a2944922f640b4a308c21204a388c8539317182e30749ef938f1d5a00543fa8b5f1972404c94953939ee21fa43ff9161258a2244a0087ef1b5a369470693931f0a441c7b787e522ba157c24a917f1cea362429d876b1dce3f5476852c39b4a36a47248195258539063f591171c92358485880850fc94b0e9f5920a9f431f2c77653a38fd24e8c7b887eea7471fac9d181f51f4247ac7a18da91b4a1fac9d181f51f4247ac96181791c8242fc8738e491d6e0f4c1e8900d24a24084a26871724d9403687387eb274607d47d091eb220d3e863f593a303ea3dc48738fa10ff236a46d287ed2586431c806923d256242a29d1cfa10ff21f3c9d14e418fd63e843fc8da51b5207d47d28e411d3d3e967b881f903da444a74fd2c30fd942fe85f8fa11d3e3e9491e90230fd61fb4a008d909f4b36a46d292c30fda07ac3f54e9fa17e07d43f550bf8fd6439c7d090bf23d61fb4a0090c71b22) (ReplayFast.packedGroup 6 0x2a8484a8f4720ee45b47338f4528864a5c8559015024a40ec96292c3191a4e8c6d68da5234e46e43fc8c1924a64cbc87f87cd18fa31749a68df525d234ac8e887f90fd63dc43f787e90f063d549e092c3059242f2929d3a317261fac7b88b0d0fde1fa49be8dcb02fa4744a0087831eaa4f0493a81eb15a62a5452490df1c7a2a94698917d1d2a285ca178e93237628fc7548aa1212a3d1c83b8e671e8a510c69f9297215640547128b8b25c62d5483d8f3d211245b464692c30fee36b46d291a71c1a1c4438a930b0e16317494491dd19fa51ac6c78f492592494c76c90a1205e2ab47108df525ee42b47429233236146e63f58f71161a2a5452487e921be38f4552907b0fde4df46e5817d23a250043c18f55278249d40f58ad31e7a4224698917d1d2a445c78687e5023e285ca17930d1fee3a4c8dd8a3f1d522a8484a8f4720ee45b47338f45288634fc84d9297215640545aa812520764b1470691b9191a4b0c9d18b931b5a36948d3919b25b631744b48cf11f8a46f484e82c91dce428c60b918f1fb231f43e78e890f3633f48bd87150a7649c474292c924a63882786c7eb26fa372c0be8f710fde1fa48e887831eaa4f0488b92c52586383485890c71a1633c4865902705920b3405e87f90fea3b9c7be8e1d1d6a349c8848e391bda150498e90cf2926053c31e92989d6b1fac7b887ef0fd24df46e5817d23a250043c18f55278249d40f58da51b5236b479a82051d6a155c916518f8fd61fa48e88f710fde3d543b792c2a6fb47443f587e926fa1f948588f710fde4b0c1e691f70fda1dec7aa876f231d47de3f787eb03d6519c80f923d1c92406a8c7c7eb0fd24df43f290b1258636948638f3f1c92342c91e82c1292e02ec0dd81bf1e6a349c73d8d1b231e169a9bed2c30fd60f343f48f710fde47446468b0d14922a5483d93a317261fdc698917d1d2a36b46d291a701224df47e4903b0ff2305c3f68ad32802437c3c18e3d23362a9462e8f3d1cd642248fb8f0d1e8225a491e929f058238cca048e9323764a5c7168a3f1d5242ac5509015212a399c7a38f4520ee510c8b68e6318fa495c69a8e8525574bdc8bd4e638fd63dc43f787e923a23d543b792c2a3ef1fac3f48f710fde474496183cd1f924e8c3fb937d0ff21fb4a0090b1161a2b4c54a907b1492437c71e8aa51e7a42243c1919b18ba3234698917d1d2a48b43e787150e16157494492ed23ee398c8e98a09155a28f47998ea51e8e2a8483b8f3122da3d14a2192ab22c231f48bd92571d0945863f58f710fde1fa48e892c3079a3f243f687830ede3d526e5c7eb0fd23dc43f792c323a238346f88dcb0fca458410181f9040a1fb499a94012726410c77d93e52061372e3f587e91ee21fbc8e890b127261fb40f593b3247a3e1480d8dcb1c92345c7aa5161a58647443f58f710fde1fa48b087ed266a3f228b0d2c323a21fac7b887ef0fd250043c18f5527823f248b093930aba4bb48fb928aa727500496190c7220e392491e9321294145863f58f710fde1fa48e887831eaa4f048b090349ffb1fb4a009230a3a31fac3f492c3079247443f694011ee21fbc0fa93a30fee49d40be817f1c1a3ff410293eb272645143f287f9294a4eac81a8df0a3a34b0c3f583c91ee21fbc0fa87e923a24ecc80f87e5247a3924858901a9b0f16843ff52ff9ee24bfc3f7549b8ff21a2c96d8d78a5871fac7b887ef25861fb40f581f90ffe526c9e08fa1221a48f470683d302f21fa46c393d70212432c6bc902726c602e43fa803d0fca42c46d28da9082e38dc8f18f92a7af16843ff4d878fd63dc43f792c30fda07ac0fc910d247a48ec3f4549b8fd63dc43f792c30fda07e40f587e91f92407c3f28e4921623dc43f787eb0fda07aca4d50858e9a1c843e4549ba936406a961cc7b0ffe1fac7b887ef0fd250049618e850f0a421464691611f4245ec9e09043040a361c93a910d02fe05e491e92309b0f1fac7b88b0d152a29243f490df1c7a2a9483d8d3122fa3a548b0870b1f421cdc94491d3147a3a9455090952126422482185c9155a3cc4847907722da17342e58a090e2231749e087ef1dc61f2c3c2940127462e4c3fb8dad1b4a469c6d48cfd03d62b4c7a294431a7e426c6c3817f02fa05ec0c5818923ee48c49eb85410a8e157470891a51ac23a249908969253e38cc8dd91e1202a38945aa8b8b1aca1fe460b8e1d25ee4ce41b491d49acb48f49e087eb1ee21fbc9d187f71c1a359499f8efd05ea472c87890f30ed648526c3c7eb1ee22c3454a8a490fd2437c698917d1d2a45843858fa10e6e4a248e98a3d1d4a2a8482185c9155a3cc43f781eb15a63d14a2193c10f9633f471e8aa520f642548499089211e41dc8b685cd0b960814504871118ba1e14a008e0d1b4a36b46c390b128e642dc2ae85610abe1f9473192ab1c82049408e811f142e287c8f09015295a306476d91291b1e3bc482e8d9f0f91363e869853b1dce3f52a56cd3f1c4a2e2c5aa8fa10e6e4774744909b0f963dc43f787e927462e4c3fb8dad1b4a469c70692f72672384401e94ad1faa362486952ab8fca2d643f58f71161a29243f48a9527462e4c3fb8dad1b4a469c6988c17010a445c81d8125023e477450b8e89143e478480a92f71c2252b49558d8f202d361e3f58f71152a29243f490df0e161cdc94487ef03d6)) (q (ReplayFast.packedGroup 6 0x5fca0787f526c647b46d88fd11ef643b43fb86a301ea04140428ecf266639ac793903d283247642ba9113288e4c94802926b040a406c8af93f90aaa37e489d939528ae00640e99154a833503c3fa93b70ff21f54959923d1b263dc43f7936321da191c3f487eb07924a043f2941921de3dec34f86a31b621fdc7e892ef02fe50440bc87ed25f61df48a3853f25ea1dbc7bb8e0f0a7614947f7540f9b261fac1e4836d059a100494087e5010a4bbc0d985a1198d50663f58d9307925062940c7e9256648f4858901aa8234acc91e87e923ea364c3f583c91ee21fbc771941120361fdc71f90b10fca4a0494a940f26c6499c9d593db1e0e0adc99e90cb0b4202e299ed3b70ff21f54959923d1ef61a8c3f4855f1dce4cf429d4f079f9e37c2a07cd930fca4bbc3fb87eb07921fd41b68279281e08b401e93db05fe3c1c66952818fd24acc91e923aa3eb158480d52d38cfe1cf496950d58fda481c78c4cd38fca37c49ad8cd2a7b71fdc7a682ef27b5364e9db87f90fb61dbc77652f39ae648c2959c7eb1ee24acc3f493dd25e54ace3b887eb1ee24acca3387eca5671fa43f58f710fde4acc0fa92f29bdf151c680855d1bde149488387c91c3a364a959c7e90fd63dc43f793b70ff24434959820521aa3bb47f193c10e72481c8fa9274a1ab1fa43f583c921de43543f58f710fde4acc8868205276e1fe46e585a10fd23dc43f794672502443410283c91fb61df48a48201221e33947e78da11e3240dc7048d7f035235ac71f90b121ce46dc3f287f724763c4ca5080bd1be200cc00f82ef21a135ae7b887ef221a1fa49648e389aff0f247b887ef25024b247e64da182fe16b493a51498fd244cc884817f2162452286ac7eb07923dc43f792b3221a08143f4928128ce22049db87f90ece1684877853b0efa1f1c3e286a321aa36840bf8eb724ea48ec2d691b7221136866d087f91e3244cc6fd853f1afe3dac70e8d6b23b5435622384430fea43543f24ffd9e4e4294042923b22661f9470e844325e9452697787e4a76f1fa497987eb1ee20f243f781f50b420b2408493b72292476410293dd21de22047fe87710ece4abc3f6877d0f8e1f147cf840106da1fd495a853b1bca39443fb82f920d21a9485c4f9f8fd63dc43f7810903ea45241e48f9f03561adc91d8eb69ffb4bcc3f58f710fde07d48fe52ef8fd63dc43f781f507924c4c97752f38ee21dbc9794f5583da3dc43f752b18fd620e47b887ef03ea4ac26e5cda91b4636ac3be920c9fd31df48cd51419be63b6c8a052a79ee24edc3f74e47a162391a9dcd2d1277141be69f8e25171641bc67b8cef0fee2e4c953921925c62e14a368e271fd14b469e083c9226948063fb91f324023f7c02992d0a66b3b3c7ef4fe9983e3fa29bec7f90f9e51de6d28dad28ee1fe28e8c53f0b9644f269bc7ef03da4aba6a3cf111a8e34da751c7cd0e221e6a6bcd23d26c635e2730ce611dd941e65c592e3170e51b47138c1f170241e4a248e85205a3a8c8bd52c38fd61fa47b887ef258647449be87ed266a47de3f78fc91b1a47da9bec7eb26fa372c0be87e91ee21fbc8e894010f063d549e092751ffa4cbc3e68ffd1e1a31f43f58f71161a2a5452487e921be38f4552907b0fde4df46e5817d23a250043c18f55278249d40f58ad31e7a4224698917d1d2a33d4863911725d248f47c287e5023e285ca17930d1fee3a4c8dd8a3f1d522a8484a8f4720ee45b47338f4528864a5c8559015024a40ec10b92c327461fdc6d68da5234e31749a68df507223d643fa920507ba3c6c7829267078148166468d2b245a48127fecf0d0fd64df46e5817d1ee21fbc3f491d10f063d549e08cf5218e445ca0092e9247a3e143f2811f1e7e49d410b92c503d64b0c9d187f71c1a36946d68ee30e221c54985855f0aba3ff47ac8e7b19fa4bb43fa874328fa45fc9808d8e9e1b1fac7b887ef0fd247443c18f550ede4b0a974c7eb1ee21fbc3f491d10f063d5496192e90ede3c32974c7eb0fd24df46e5817d23a250047b887ef0f063d549e092750e221f349974f0d8fd64df46e5817d1ee21fbc3f491d10f063d549e08cf5218e445ca008f0d1f0a1f9408f8f3f258a49d40f58e0d1b4a36b49748c1718323ad491687cf0e2a15747fe8cfd1cf64bb46c787431b1245fc73a52e9a7461fac9be8dcb02fa3dc43f787e923a21e0c7aa93c119ea431c88b94011e1a3e143f2812520764b0c9a68df518ba31f4586927503d62b4c54a8a4921be38f45528d3122fa3a5408f8a17285e4c347fb8e93237628fc7548aa1212a3d1c83b8e671e8a510c94b90ab202a41ec79e908922da4b146468dad1b4a469c9748d2b07ba080c83f8f2b1e6a1fd486692712425431e7068e4926b636348634f0d8fd63dc45868a9514921fa486f8e3d154a41ec3f7937d1b9605f48e894010f063d549e0927503d62b4c79e9089258632349d18b930fee34c48be8e951b5a36948d391171e1a1f94986903b024a047c7fb8a17252e3a4c8dd942f215628fc7549015154242547338f471e8a41dca21916d237215ec79a8eb518ba080c1028c191d0a410c63e934d255546e63f58f71161a2a5452487e921be38f4552907b0fde4df46e5817d23a250043c18f55278249d40f58ad31e7a4224698917d1d2a445c78687e5023e285ca17930d1fee3a4c8dd8a3f1d52) (ReplayFast.packedGroup 6 0x1f5c9484d939b2644d2769c3df0ffd3d1e1f087fea6db0af43ff4e27856e1ffa8bcc2af0ffd43f61f787fe9d630f743ff4f3b86c21ffaa21c36f0ffd424616087fe9d2b0ae43ff5089859a1ffa90dc3670ffd4f2e8d393ca9f9b47647e64cd99eaa336292ed25d0fd54f8e9f187eaa3cb4b0c8f24f37a64e3cdaa38d47728e139c6a3b8e70a69b4d343ff500385fe400a7eecfdd0ff137766d98ddca4ab42c492a52d3a60e4b4a9e6cd2d279941d683a921a9c974d64725521ba6b2486a849d3ab2126422279ed3ab1e7a42228b5d3ab22d64222746ce8d1d2945f68be8e94a83b4eaca0e54afa75652baa32d3ab28c951169d594449f531fac3ed93c11f5151de0fa93329fbb3f743eb94769a2b43047ef8d15085947163fc87cf238941de3bf879aa4c342c493053f38d364fca847d33327564d648be8e9502da285ca178aad211e41dc94f8e33147a3a945508e931cce4a5c84894431a7e46ec8f090151c4a2e2c56987ff1aba4d9ca359099169e3d245b4902f170e42b475990a3213e3cec9ce8eb121fa45e4713917b183e3a149b683dd18ba0eec8885207837a2ab28a7d3ab229d48ae915927f227a481c3f5522ba4561fac93f9207a66607d49f5522ba36e48f49158cc71a834ccc3f581f50fd23d7c884522ba2661fb48fd87d51b2640dc3a7927f0fd64ccc0fa9487245549fe999923d0fda1df47d088910fd23a8c80e8e530e321fdc5c992db1c3a49fc6638d4123b23cd497e913d0406481a93fd3ab26b225a47d087eb24fe490c54a907b15a628c49e08a491c7a2a9479e90890fda4ab48be8e950e6e4a248e98a3d1d4a2a8484a8f4720ee45b45048c5d0fd202143be8cc7191a364c96285091d7e445c8d28ed51da605fc55685310a5e4e5489f929f1e62285c2e590371c663d1450f92d528d6510c8f08b531e9234fc80a94a9205e426c5c590ad25c6428c9d38b8728da389c9c48c172902307c83c936d243251246c59360a7134ccc9c7942527121fd26a0d33327564d6496d89691c3a3df49218fa1152a41ec5698a3111224f045248e3d154a3cf484487ed255a45f474a87370fd2407494491d3147a3a9455090951e8e41dc8b68e530e322e4c3fb877d1d4631743f58085247a32348849473236e165c77d913f23a22ab410292fd02fe4a7c81d8f3102e205ac0b691171c663d1450b8125237651aca2191dd1a8247847a48d3f22e62e2480a902f25c638948568b85214651b49d38e27170251248168c2121664db47448c1722f64e3ca3087f516be40948098e23213e4c5c8418ead18393dbe9998fa12782442485887e5112222043f58085228e1c2c2cb8fc925861e347718737198e439c3fb8f6f285a36ac2d0876b238a499c08491a3265a33b46c7817d0126396c96481c8a3474ccc34f8d2ea85b1fb46f9942d206e35cc89f4f739ee24ccc7d087d50fd607d48ec857b271a444c7d28ef3040a1fb48998e471ee605fc3f28ecf010a3adc73894712346106c20e9446a43f4ccc91e927f1b1a473a9f7d333040608143ea81790fda05fc8ec820d042205b49f7921f1c92361c89985490a823b546e54d87a18a4cca90fd33302f208143ea820303524764106821127de487c6c34dcba666080c10281790fda05fc0428193031e1f94877939f21621e448848dcb1e3243547238cb125a63874680924f1ffa4a6290fc17f0cfe49fc86a87e50f224e7a9f7cf7126661f540bc817f198e3f8c86a4d879b26361c8f493331ee21fd40bc87ed221a4fbc3ea820502fe1df486a87390faa364c90f8f7126664434102817902fe3f8ca0a8715246d51c609294709ce304740bd8e709b971f546e54ddb8fca1fa49cf90b11bb54936926873124824f6a9f0d3e10ffd430e81a8fcf218550b639c920aa6b331ec6c98c7ca0070f4c8014e599cb21f9287ac7e9247a43d479a8e38a7971fdc5c893caa11f50c45528f331e8e423c56a8f3121be4d645504cef97261fdc6778cf7243250b2909d2131be146ee74991baa7573dc458653339ee21fba9b1d029257241f2663c7391f413f767c38fdca3f31df491652b39db61a7c820d041241550768479076a6af50bca188aa51e6642545568aa120023a9450493569d7b3d5475e52818abe1e8a6c9cd9325023dc43f781f50fd5396672c941ca76f0bbc90052818ee6364c3f583c9250239249db87f90faa3dc43f792b3247a3c9c8fc87e5024a331c9b191ed1b6243b43fb8ecf26664eac94a83f307ee0adc05493fb078a08442cb921319c24f4c6f852959b264edc3fc87d51ee21fbc959923d198e4d8c8768ecf23da4ccc9408e490fd60f247938eb723f21f9494a949b293a36c43fb93ab207a4b1409291b523524f4c6a683c1042247641f887e90b2e4dcc7d187ed017207043be8ee71cbe1dbc3d14d4d9a9a3d3486580b89e9b007c00e913aa36b4edc9598d931ee21fbc9b1923d1b621fdc1e48401078a46d47a693d0998f4a049db87f90faa4acc91e949b293a39246c987eb079247e43f28eb70fea0db466382cd03661002a4dd1f90fca364c3f583c9250239243f493b70ff21f547b887ef256648f4706949b1af23b4434d87f5204e44bc01e836d198e3b3c7bc84012202343c118925b0fd947e69db87f90faa4a04959923d258647e2940cd930fd60f243f493b70ff21f547b887ef256648f494087e525de)))) (q (q (q (ReplayFast.packedGroup 6 0x3e3c9bd4f3f8fd64a048a39391228e51dc79f9281266647243f291bf244644148468f431f1a1fdc3fa933727ca4dfc93393db26f5488e999928128ee10848a38e4924464cac8299471023a38eca3b93e51d2a4dea71dc4091e7637d274ad4771d2a400c82d87f703563da48ec8dc49e7f4a04a3b91c90fca3b1c17682f727ee3cfc9b48e0b26f546fe8df8e3b265248f49ea5329a50238ec9948e3f220938ee3f48e3f1c764c8488393332502451c71f91bf1b0e38ec7248e911a161f943f59223023a4db4a3890db265637ac81b8e0b0e32393c9208f5f1b8a4ccc6a884211fca0cb40d5905a9aa31fac17682f726f5436e3fb82f921b609ec7f28fdf2482354475d90589c7738fc88291471c7e46fc6c39131250248f47af946d1c76156c82c914b2592434a71dce3f237e48f47af8e73228e361c3f585491c764a04920939f0a1e3a4475f87e522964654176935ba7ca4d6a8cacd870fd6024403e93c5247a32c48a39281266610848ca90271ff245e43fa935b08a64c7468f93a5266a438a8dfd4770fd538ee71d92db228e4a0499987e9237e3924685922326563a443f587e519b651c49b692c71bd2441a963d1d91ebe0ccc19592c69bd34a043f48d870b5e16a48df8e491d22451c71c90591bd237968a590d29bd337a46f292b127e941663f4854124494db63f4857b0e2238e28a3c7e90ff24b6c9409333228e38fc85890e70fca1fdc9b69059293238343f5929d1e5608b4a25926f04f23bbc68383c52276411469d91a0a53b1fe4940914721ce41643f58d870a9214fc2a08e3f25b6526470690b10fca1fd422990cf25861264846929d1be6382481a937ba6b64dec6f8529d8fea1a1c87387f7216e38fc9408e0b1f8244848718db51d9e3f3c7778df0a0b351dc3f5536da6da51dc3f5536da502451c71f90e70ff24b6c3fb94991c1a42c43f287eb26da41646f8935b02fa3ada82cc7f925024b6c7a390589c1b1fe499992db1c1a4a7465d536da0064db494687f4a28f1fe424c91bfa5b6441265dd3db1d9e3d82940c7eb0b4247baa2dd0a3202a516a952d2a5220d361e6c393330fd647bc940946d247a32ec8df92c5228e5164884879121621f9408f811d024a205475b817f227e500465892871f8e1c4497290351b354b9685887e51c7e1fdc8f793f721b609ec9bf90f727b64b946a88f3b1be9366e98590b10fca38fc8f793330ff24a7489590ed1d9e366c9ed905d21a63ffc89c8cf902fa37c28dfd28128da1fac8f791be99771fac8f78cbb0fd647bc6c392c5221242c47e487e4a5031fac940936128ce468c6c38e2f214a4b148a391090f2245c2852d1a30fd647bc85293949c5f468c3f591ef1c5e42949ca4e2f8fd647bc94092c525fe1e448e491331c5e1f92940d4811ce6468c3f487eb23de4a046e591c90fca205475b877d02fe44ca6e5c7eb03ae3adc40a91c90fc94a063f591ef2902468c7eb90a503ae4e526c3c7e90fd6361c2d091ee9b0f4764a408e732346361c3f5877d250235a489990a502fe3adc40a91c90fc94a063fc87cf25024f0a6c3d1d9290239cc3c791c90fca1fac989d1a3290e44cc0eb93129ad3353c0ec8d68a7771fb429f85cb2265435e86b87f6a88f3eac82453299c764ca2999c7eb083651dc3f49333264e511c911932b19b64eec2d0934ca88f51dc7af923d220938de7a4916ea6674ccc3f48ee328ee106c99392031c7215249628ebf1fae38440bd93baa6274c4c7eb53338fda41be1cc87f71a9e1fa2662d02d19894d8e85690a2a7574eac9b15359a6b241ba8e7d1cf26654af695e9332a3fb47f49994f719ee238da83cd35920f143c68789332a3ef3dc48fb4e619cc24cca6c7cd8f26654ee67b893b89f4b3e949994d379ee234daa33cf7128cd33b60fc933299fb33f499951159ee24452870d3331ee24382991cf71264545468a89332a3d747ac99951139ee2444a7a9cf5326654f3e9e79332a28b45149994f059e0a4ccaa2ed45d266534be6979332a7374e6c9995277a75649da7f1d3331ee23f8a83ed3ab20f9419e83393329e733ce49994fc99f924cca9d9d3b3266544667b891189eb73dc47ad5163a2c64cca7f5cf711fd538d671a9332a7934eac9e45099a756426296ed2dd266540569d59014a84b50949994d2ba6b234aaa11d42326654ef69de9332a7634ec499953d59ee24f529eecf7127b94fae9f59332a6174c2c9995377a6ee4cca9c6d38d2665391672293329c7738ec99952c9a5924cca8d1c205266544367b8910ca2ef4eac8bb4ef39ee23bca907cf71241d443e7b8910ea18b4314999508ba756422a8bdd35922f5428e9d590a2a09b3dc48265061a0c24cca824d04926653f567ea93329eff3dfc9994fc39ee23f0a7b1cf63266550b67b88ef29cdb39b49994ead840e4cca841c1fb26654c5e0b89332a02705ac9995025820a4ccaa30c0f5266542ce0f59332a05b0424999517383f24cca9b0c2112665362e1069332a893080c99952199ee24452a40cf7122254e267b8910ea8db3dc4886534982da4cca8b7d3ab16a62db45a78b69170e41ec8b5916f142e4d5c81794af215a34fca2890a31716427c9a44f5d9eba1f926a7d3330fd6439c38c8d4e9b63409c8448db10fe94f9e9f391390fea409c6d852b1a56242f27a2cf711de544d6a388df4a523368c6d587f90c8a) (ReplayFast.packedGroup 6 0x508c3e4871921c63cd46ee8de321624b2a8d3d2c31be64d0c8d38ad30fda437c50b92ad22fa50bc51e8ea515423cc4a228d3f1c4a2e2c71e8e83154e3cf48b6909b2376486c8168e8522f630649e59417288e34ac90e8e8f172242d29facf4528ee1fa473093c123ba3fd47cd90b30fda1df475193090fea3eac95f9391205a3234742917b16be2b4c52490df1c7a3a0c9918a17255a45f4a178a3d1d4a2a9c79e8a9526ae52bc8b68c5d12d240049c58e151412511450f93f5183241849148d092796511c688904f037e02ea9e5c27b279548a660c8cb51dbe4f2e1dc83b12432314c9038e8923c240549e550619e8a51dc85987e91cc24f0498491dd0fea3eac95f8ff51f364fd481692b51c1236bc6d9904b1d9e418465a8d111a12413c91753f58fda17249c5877d284a1f3c3cd93f5245252546d78db327d14776a3b8c8d1d0a45ec3f48e61278242cc3f6877d26121fd43fc87cf0f3633f48ee938b0b9252546f3924f0eae37849fa92290d461ca46d78db71b66446c89086b3088e457a8eed0b315a61fb4956917d14924c8c50b94770fd2398454a9357295e437c7a289690ff21f3c80e877d0f361c549448e15288a34fc5048a1f0e322e4c3fb9243182e4f04751930916be317455693c9253e4784744901523ba46947128f1f20e22e2c93b908b2945495e92b8eb12425511ea2387f89cc33bb44498e609e8b126484487f50fd23d147c893b11de651b491e8f43203642348e48e3f1afa50f477688930f3150f63f287f71e8a52048ec908908a64f04a1e934d1f6e3f246ee817b02fa1fb46fa93371c56384c867904b1d9e47e49f2921d21ee09447c751f98fda3e448fc87f89afb3e443f48f451de651b491e91c90fca406c85b8f4317261fdc846948123b24ec48448b5f08a629242ca8aad191a4c8c50b871126161c2c38a91f50aba3174776928914624f0454a878d290e3a6c71e934d1f6e3f2483d8ddd226628f455287ed15a645ac6be8ea51e664ab499b8aa1295e45f4798916d1412511450f8d991ffe433c81691111c0e1fe460b8eb11bea34ac919924322ed366682591211b32460a779d3b10fd23d147c8932322e643143f68e6127823bcc96487190fee3c2491e92db1ce61fe48ec827b26261f9428690b11bca4b2a989c7f90fd21c6438a92c9278245cc3f690c523463d14991922126264cb491b855b2296363a784cf911cc24f0480d91c90aba4c4c3f24ef39f2243143f48e611e8a3f8c3fc8ef31f223f8c3fc93c11e8a50f40d58ff4a7631fa47a28f911dc64ec49b583970fee3d0c784923d1ce651b40d5943da7823f327f1d0c524594ec677187e91e8a3e449d8923d1ce651b47f183b51cc24f04a1e8fcca7633b8c3f48f451f223d0c8e487f70fca0e449d8817b023a3f5c9e08eed11261e629d8cdf5269a4f0477688930f313d1684487f521661fb43f48f9126463d143fc92db0d0e4ec43e791f925824f049e1912b19fa15842af86a320ba434a78fd21b1e3d3d167d58f449e3f0e5c78f4f458fd23e447a28e6127824a8c7a38ed321661fb496190890fea114c89c8fff20764a9474c9337274a49cc24d91c8a4e74f0489c921b0fca49cc042944aa74b1fd43f692a5266e1fa47c88e6108a61c649d292030a7e16a46f58f170bfa3f042bc91aca4e71f94042902d278244e47ff87f71bba09ec1c89272a07740b43f48f911e8a39849e0913924363ffc9518f471da64b0c84487f508a642cc3f690b121ce1f946ee87f7010a09ec81d8df5072251cc74c933724e7412ca1290f1265a0bd490e90cb02fa49cc8ab8015222d51ce85b94730fda474424d87f5293242347df9369209644846e185ff1b7e366440185cd1bfd37ae29f90e71bd54a8e7a287e91f224a8a6f5cdeb0e7e3b0c88f8d01278a3a0285ad0b522dd4a8e7fa93c11cc13d16859877d0fd93ede90d8f1ea6474c8c9e091ef1dda1fa49858fb721661fb43be87989f6f3edc9a48f449f6f4c8c8f793c11dda1f3c3fc5323a6924c8c7db90b30fda1fa4951944326964c548889383247a02c405593cf2162391c8d98da323894f3ea2187e5023e4f3ca2193aea7074e0c7b287e4a7071fd43fc90b30fda1fa4858844d291a1f3c9c1912d19fa412c34d869f0bd64ada7b2d115007606e49e75323a6924c8ca1687f8a6474d24991944326963edc9c4931501663d947b087cf1d9e3a84907877f0f353d9698487f52692510c98a8fb726463d947b0545592d24f2283ed0b1256d4e2e3f692870b0a4e2aa0ed34f1c7a2a9483d917d26ae424c7198e93285e28f47528aa11cce50748b6907d229e51545bd825b16f142267c8908927823bb49de88930f31512e81d8df4a1131684844944b227142262d09088a26f4b6c9b49136a57350bc95c92469f2316843f591ef1f221fb47aa901f015a34daa05d02d28153e462d08f909e7f15ec9cf4f919f2251dc3f54f919f221fac79f8e7323b248f4a3693eb25b6451c94093330fd24e7c6c38fcd1ad21f942a4817f1d8e10843bf8f19236e38e42878ebf1d22452c8ca4ec79e7e39cc8ec8f91273e1f943f487eb228e4a041768ec71c724d6c7484f919f223cfc91e9281228e1fdc17c92db264246fc13d8d030fd2361c2ae8ff29e7f3cfc3f450dda27234d486e4ff38fee1faca3b93331f5a4f6c6da8f8f0fca14347f94f8f8fd6)) (q (ReplayFast.packedGroup 6 0x433c65893f119ba3d444015221888e49c27d5ca95285647747a289692646285c7d587e5010a3c9c75b87e914920474092922127c21fe460b91bd26fa400474d9431154a3ccc98590011d3650c4552907b2126468c64689691d0a39843e7924322f6483c83b81d50e2a1c4438c87ed15a652548e18c5d0fee2e4c95694af1c223a249348e1522da37d4919914ea6fb323454a8fc9218a51240d3919b1d0a27fc62e924322f64f2474453e1a44247747d587e5010a3adc0d58ff4a6175124910d1dd1e8a51b481687f924421f3c83b5221a3ba52047588f451f561f943f4946d205a1fe480980851e4e049408e91bd258a47647b48b93182e4094a30923d14923adc9108c8d152a25a49918a171dc64c2c38a87110e163bb49078f7b2512470c62e93e11d0a3cec921869f26fa45ec6fa8f251d1215748e68fc9279147368e681dd03b62b544c0929f24d250729f0d32323ba3d147d587e50fd21c540428f27023a04949858eed0f1a483c3888ee31d6251b481687f9247a48849f08f1b26f2104420787ed2462495c9f88cb121da3b3c31e8647078a3ffc96791cc9f573ac48ee93230fd243bc8588fab0ff2349ca408f631d8a406c8d9930b260e3b6c7bd4d27a6463d148ee8eb10fd243bc7d587f91a4e4764722923b1d6e05fc8a18fe2a0ef41dc9075143a3464c2c2ab8eed241e1e348a14d27a646477475887e921de42c42269109273e349c98592c91dda14ec7ff86f7257e341c6eb906d22a13eae3f4844d205a3eaca16946d257e47649cf92c90a753cee79d8d3522224f9c8138d3b0fee499c1e2536b83564dac6fa5257a892495a758d3090fe9343e68780b8a85750ac9848eb10fe950ae9e091ef1cc21fa2758ceb12646285c55690011d363d144b4942b1d1a282450f8a3f23ba40d49a687e9149250c47528e83154e2a547e78aa126ae424c88c905f1d6e407c0d6916502f61fb4569914528da525c82d911126d64ab486f94af0ff2305c91e8df11b620eec6fa8e331cce49a48b692430fee2e4c62e91d727a6453c6468d2aa0bf477488c91d90fd243bc55693231c92021493087e5089a49c47ff905f0c2244449c88f61240e3d8c3fc5119955a4e24a4081bd035a416c0558eb69d633ac488c87f49d633ac497351198fd24774a24946d23fa1fe47b1911923b23ac455693232476430c8f790ef22223c147ff9271089a1f9473891ef222247743fc8f6326d60ecc9bc84031fe21f3c89550c38fd2430c9e08e60a1871fa48ee911923b251247588aad264643bc8888f691ffe0ecc1dc83b524e211343f290c31a2a430468f842ca4c31f942869260a4d345f48008a09143e28e48b48a9d24d2355a6b7c7ed206e482c6f98d6f220d477685987e928ee39849e093090fea47746d292b319fa1f3c3fc8fab1fea4e4421384252322445267ecf45216651dc3f48e6127821fb498487f523ba36945af8a4912d24c8c7298cfd0e2a39ec3a38743230a46248bf85a521761fe4a1785c91a3550be3f6877d1ca636bc9218ad3255a45f450b8e61152a4d5ca5790df203a1c549448e15288a34fc38c8b931c7a3a0ca178a3d1d4a2a9c79e916d1d464f046468c171ef63df470e8d77206e50046fd93f126864a7c9608b531c6639e45b6944116f642ac8a79079202a415a6bbc7ed1ca61c543be8f19227a3bec2a092cf1a024c746bb8e750e4e1d5c29091249b5f1a6c34f8edb1e2e157495452b38fda1df491e902d0ff21f3c7bd87bd256536968ee94770fd239849e090b30fda1df498487f52646368c6d28daf1b6e36cc98c87cf0f3633f495a923d205a47d48468ec11ef63c9465887bb0f7a42dc2af855d20ba380429d84471ed94ad6a3b87e91cc24f047a290b30fda1df4751930923ba36bc6d993190f9e33f480e879b0e7e1fd454a8a49191a25a499192b5182e4b048258451088e42f494d912d21ca4c743dd87bd227a49e47b685751c0142f67a294770fd239849e090b30fda1df475193090fea4c8c4b48c8d14922a548ee8daf0e7e36cc98c87cf0f36407467e92b5182e4b048258ee7089a1f9404280bd088e114485e90e10e323b8c6db8e0927c23b3c30790fd222248646c59317076647cc2e48ed9246a1d5c89287291eda3bec89851f38fee495c8f98d14a0973b8c79693092096448476793312433486421483c0a6634c243fa864724862d7c3f6877d21be4ab48ec9331211e4ed49128d810a754cc699887eca1fb43f421183c4a17b51dc3f48e61278242f48ee53318b923b6491a92711bc6180c96285610ab638049259330a56b1fd47d59425256a412a98cc7f50ff240b47d58ff5257e4ad4212931920954776a3b87e91cc24f047a293090fea47748168fab257e4ad481a8cf127ea38246d78db31be2412c76790f1284a344465a53f5a1662b4c3f487ed21be4c8c50b94771cc22a54956917d14923d144b493f5253e38cca2090ab202a47748168fab19e24f0481a92c3155a1df475193090fea4ad495f8ff526ae52bc62e91a71b564a1c6ee94470fee1c6487393a92316447c78b808523464c1496290f4a88f09ec90e94469bbb4f0481a92c31f5640b43be94250f9e1e6c83e8ee30e321f943fb8ddd04f6487419f90c11fa5469e9e0903525863e6c9c8902d26122d7c3fa8a950fda1df452487e9191a37cc8d394250f9e1e6c7c38edb1b76) (ReplayFast.packedGroup 6 0x4fac3f692c31be64f746d38dd10e7a527a9eec8812855369e8579107248650ac3f48da727ba4fac3f68d01258637cc72387e5010a39c4a3b87d5246e3d7c887910d235a468c9f787f7226644f466f92670732521c6a08e3f1f8e43246da8fad27ee44ac79b8f60a46f1fb47c8942b0faa441c3f48e470fca02147389477205a44ac7b08f3721de337c9dc817f0f6648da79bcecf0fda3e44a1587d5220e1fa468094771e6e4b6c75b93c127723dcc3d991ad221244f43fb8e3f1f8e43246da841d1f594b6e3f4910728561f540bf92370f661ce46c953eba8561f5437a874d1b264b0c39c8df2a7bb50ac3f490af2486369ca3b87d50fda48f47be8e1d271a4f74887910d11024fac96193ef1be6337c96d87e521623e749cf92d31bda3c548849131249e14fc7b685ad0886460a96dd42b0fd242bc9218da728ee4b6c3ea9107110248f4887910d27de337c3f680851d6e48ac9e093b90a821d34a4fd225293d369e66392c31be5490e921942b0faa42bc3f692ad22fa1fa45698a491c7a3a0c7428da71b5a4a1c83e929f226e1f944b48e331d26474491e8f17191a3e848cd922d203a49fc9c5873722f62a5462e87190aae156c2a0855d155a340494491a5154a3a24440913123764ae48b5874d1e6635c451f8ea923c237bca578e8b154240548b690291e6240bca2290ad1a7e3894851909b1d1a2e2c9d38c1719de4d746c74f17a3a242bc3f68da71b5a1fa483e87e528561f54a3b93eb25523c5c86a855d290e1e8a8e8d0af0fda369c6d692870fd24744883942b0faa46cc90590411ae6468c2e68f57227e48c42a085490ab21e6c76a94772736458c89593490d421ecc3dc8f6b1b261cdc68085250a76356489251078fda441ca1587e92586487a883d42b0d161a143fa87ed23f619fc33a90270fd2506c7238fa72416441c3fb87e51c7e495413c8e57045a00f4875811d024a0d8c78080b91bea351c6868ccb072244ec68982571be24fcc801936525e648b2857ce6d215e519c3f48e6d228a40943fb942b0d0a1fd413c91fb0cfe19d43f487d521664b0c8b98179243e47c47d387e51f7a3dc472a8e3f1f423f2420e8f8aa04b50ac73687d5216645cc812910d247a44aa812ce6d0d3e1fa48a287f7216645cc886923d1c8e1f94933942b110242cc8b9910d204a05e4a1587e91cda45143fb87d527b24ecc7e48fa11b260f4c8378f9b1b8a4dcc0e2901305de471a736d4670ff13986440942aa8cf40b4a3350afa15e51829ecc597285545166a7871924595186a2d93b3a78242cc3f491732756407aa2dd42b1f4242cc3ea945b276651847d29317202647ac8b9914502f21fa46a787f720de44ac34f93d924ce1fd43808d931cc23e6c7369373038a32cc1778e431fbe371c3f253d99f4a4c5c809817922e6353c3fb906f216650ac9ec88811b263e6c6769373038a3e4c67982ef24023ee47ba545b8b2e50aa857d42b215e3e8434287e91a9e516c85992c326ca41bc8f58d758fee1fd413c841d236638fc8588f8b0fc93ebe3fa82791cae1f948588f9d1f5e35d4881545ba3ee1fa2857c76b28554eae91d923d22193a367468e33237628e49d59169205e2a7485790ad2156516a730c3d301163ada8f7c7d526ca37cc3a78d9299db3e6c676840d26e541063f687d5241a36ac820542ba8564f048f78e610fd150aea1591dd1e8a25a49918a17152a49c494f90351f9e3a349c88c5d2612495c8278df11d0a3c9c75b901f292e4244962817b0fda2b4c0d581b120aa43749569481273627fc90d934f1c6647643fc8c1728d646f48dd87e91492490c7a491e127924d5ca208e15205e405474494af28ca42b47128b551c9634fc8518b8b1c463da43fb8b932466522a984d30925863eac75891dd28da468c8b98db1271250b491e87e921de48ec75b934d1c264f4c8734db1a8da45cc3f68fab1d62477499191d90fd243bc6d8934d1d6e3f3493a808524764b248db87e52596113492c853aa69b4d340bd936aa8db4d347d58eb123ba5204a36939b23b248f43fc87e921de36c43e7923b1ef63adc34f8dc702f644d43f25391a7221fe43eb8eb123ba3eac94890271fc248f47a987e8a52341549c887f90fae4b0c758929123ba0eeca408e45209a468c8628fdd233a41043f65391a3ba50b41dd9390a4e347749388ff5037a4e6a938c7f91d6249c48ee8e391ec651b4a4083bb257a4ff2938d2710fca4c8c7a291dd1c72520495f8f27258a3adc66d91d91f56389c93d90dd1dce343c05c8ccd1b6237c48018f690fed36c69e98f690fed389e99191dd1d6238e4a4092bf1e4e4b143f492710fca3eac8ec932728e23adc0bf8cdb0ff23d8c81390911c4e36c479d8ebd0fed3cee3f687f91ec23cec2e4877d1bea44cc9dd8f191c26150492590cf244149c699191dd1d6238e4a4092bf1e4e4b143f491d90ff23d8c7d5844d216249ec93890911c4e1bec37b8db10fee436475ecebd24b94afe8ee8e3929024764a368eb12646021405587e5257e113493890ef0fd138e63f481ad1c72477475b80850fca42c47248eb11fae4b147ae87f7089a3eac991923d1ebe49c47ff86f71a0e413c75e87ed259640fa71cd1dd035a48ec75b53279dc64c9c71c4d0f9c4e343c82d50e78fda1fe43fb86410e323da487392031ebe4e342bc857521ae151c2a093771ade))) (q (q (ReplayFast.packedGroup 6 0x2d5486f8f2d18ba4b0c9e08c8d0fea2d847e1923d26aa3cd49a49317142e3d2481790ad21464e9c5c38eb31b5e30248319087268a41d43be90b91c461fdc941909f273a305c9c794270fca382c83e528397261fdc80390e10fea34fc7128f2d18ba50ac2d08b47168a4a0c1219427182e41e49ac928f209e025c8f45427a856168480382c5284e33c4827922f243a485a843d3a721361fa4a1592c30b42401c8439453213e305c9c787e520fa4b549654fc3a85642cc81687db1dda1ce480387e9210634bc6d7c77d1ca61ef46d753ab910250aa816d42b0b4250ac3e587f9205a401c9d591d91f854eae3fc942b200e42cc9d58ad3152a41ec7ad87e921be292471e8aa51e7a4ab48be90ff1dda1cdc94491d3147a3a945509095295e45b47968c5d207e1fd45af89691e5e3064646901f142e3854a228d3f21364d7c715929f1bee38cc9b3946b252e2d4c7a490ab16da40bc80a8b8b278e2d3c83a8b691c462e1c9ec8eb326c54d7e3fc942b200e42cc9d58ad3152a41ec8168f5b0fd2437c5248e3d154a3cf4956917d21fe3bb439b928923a628f47528aa1212a52bc8b68969207e1fd4380901f142e3854a228d3f21363cb462e8b5f1e5e3064646871926be2e4c9b88e3328d64a5c7a490ab205e40547128b8b25c633dc9b393c7169e41d45b48e23170e4f649b1d39d155a4d8c84f4cf799ee1fa48038ebf25964b743f2940d1cb6363a80fd02d200e4d247e14f5ba85642cc3f487110fb2394a87fd0b30f0250ac3f4870b21fd40fe3fc9007205a4e3c3f282c50fd251246788f3526be40fa859d0070fda42cc7ad87f8a7573d6c80350b38fda1fa4841d42b0fb63bb49e09007210642cc9d5901ea00f50ac803877f28ce1f54883877d0fda16847f55107a20e50aca33945b0cea19fc9619365271a4c9c34294770fd252043f68d4f23d635d48fb54818efa401a9c6d2c328ee1fa48ec938d2902468c7d28d6ea8b7401ca33878f0efa516c3f652dd8b2e50aa883d1070fd251dc0bc8cdea20f401c3be87eca8cf401ca33877d0fd9519ea3387f8a00f4b0c80387e9220e437c3f692dd285639b48a287f72166518481386750d0a4d948f587f51f5e0d8c1b4947ea00f50ac3f4910721be1fb473687d5145e28c42a2900727823ea41e891c31b9a48943d15107a8561fa488387f91cc242bc3fb90b9205a51dc7af87cb0e323da43d193c121dd42e63e587190f3542bea1587cb220e1fe4a1587e9215e40b43f690b9198e3e8439b8e831a02442c3a78eeb206e4b0c87b913d1be64bf42c3922525fd442e85c942b1f421cdc85787ed0fd23a0c88387f9205a442c13d8e850f8a1f248d185cd25fa367479a934921ee46b496591991e2a1f94771905d265a363a742d0b928563e8439b93c11d0a32348bd8cc7220e1fe43f490af205a442c13d8a9518321fb4956917d15a6292483382f505d6407475190ff253e36548cb928918ba18ac76f91d317260b141588efd147a4f643fa8b5f209e16847028ea5155a25a455092c327be05f47198f311be6445c8dd946b288a4d0c0a791e1142e405471b4e839d0a42e46468e8322f542e688387f928561fa4857902d04f61fb4a3b839905f242e47af902725864e6c8d68e351a064b443f2874f216214346628f9d1bb63c52681cd031f221fe4996900925f23f52965c7e921624b2c9cf4e3588423f3c71a539ba20e1fe4a15902d2172409ca3b939b23460be413d874d1bc2364c39c9066a217441c3fc827b1d0a50ac3e5910b22f63234a3b82f91cc241249cd90272346502c3a68de11b261ce4833510b9cc2441c3fc827b285640b4a05874d1d0651dc17c939b2172442c6819423204e0aec1878df125a23f3a741d0af15a6292471e8e83220e2a545528f3d0fda4ab48be8d5d23a628f47528aa1212a52bc8b68a091b9a37548d2942b0e9a30643f48dd32692285c50f8a3922d22a7484b944528aa302484287c91bbe31746f18aad1d122d1c8f093c916a640544b494a921122d7ca285455a856331c88387f904f62a5460c90af14921fa483382f51d46365462e8e8927b21684a2a4dd3a8561d346e98dd5220e1fe4816827b215e1fb488a92fd1efe523c3958fbd0781502e88387f9205a4b0c3f490af0fda50aca0591d9254e4bf46638fa10e6e34049548df30e9e36e471487c51dbe36fc29982c521c5502e88387f9205a09ec3f490af0fda50ac8d6940b1f421cdc68090f71bae46647b790b1244a46dc3f28efb227e3624771932d1b1e4d2497e50f78fd2407475f540b8fda46b43fc902d04f61fa47c8947707320be4953939b281642e488591a3204e43dc9208cdf1d7e05fc6e750f7a1ee3eb468c933f242949063f48e3f24821c5478a5107a15e441ca1587d50fda4ab48be8ad3149238f474187e91d0a490c6d58da31b52382c3a7869f253e48348a091a30b922ab48b593eb152a47bc55285a11e6625a4a578e3322da3a4c8dd92b9147e3aa48f08aa1202a3cc4a228d3f1c4a426c5c5910d28ee32348cd922d1a5e1c2c39b871922f6317491e9289172651ac97193551e6a4d2450b8f49205e42b485193a7170e4ed46ea92d51bc6469484f91231d124efc04e8cef22ce2d7a9dac7e90fda4ed49158d8d1e2948ae3f487ed28564ed4680922aa21b443491e8d2ea7d72204a155243a15e441c921942b0fd2) (ReplayFast.packedGroup 5 0x34be8038eed28ee47f43fc942b28923d8ca2e87e924761f6c69791d911024f8c9dc8f271d6e336c78d94710fca391c9cf8dc10f2a364a9dcd1fd0ff250ac3ed90071dda51dc7c894491ec634bc44087b527714f8e8038eed28ee47f43fc94491ec61fa491d87ed23ee4f8c1e88cd89fe3401c77683c51fe2101c69687ec9fe347f43fc942b0fb6401c776947728923d8c697945d0fd247644408ff11f360f9c96890ef1f9e3da478187f69a5b401c7769477285651743f491d90b2e100c2028417083243bc7938eb71ed234b49e68cdb1bea38441f292cb248240cc79c50038fca1fdc8fe87f91dda3e44a3b942b204e1a1405c90030fea09e411693db20723c42809ceed200e51dc8098ead222547f6776900728ee47f2776d42b0f9650ac776876b285640b43ed8eed0eba1fa481690831fd242ca841d42b2166401c81687db1dda1ce43f49083247a36bc697523da85642cc81687db1dda1ce480387e9210636bc803942b28921fa491e8f35216640b43ed901d1dda1ce484192c30e6e464c81b8df3275634046fb8e2b0b0e32da9d5d0b3205a50ac3ed8eed0e724eac961900728923f0c3f4923d1e6a4384956942529261f94841873726aa4d2470e8f7d1ca649fc6ec92cf263a14b43939124a32742cc816942b0fb63bb439c93ab2586401ca248fc30fd248f479a90e1255a5094a4987e5010a168484187371c3a3df4729927f1a0237648c98ee7013a456aa49c7e920fa524c2fe92caa55b43845af8c092856165c5568a9521664ab48be85a112d24a7c71991bb1d264ae451f8ea915423cc481687db1dda1ce480394490fd2420c56994451492478480a8e2528622a9479994af1a7e2e2c86f8737203a4a24a3593552692285c7a4902f215a428c9d38b871d6638747be8fc320f645ac8b6909b1e5a317496193ab191a305ca0f92850c7a41d47298e23259e4e7493f909f0fca4d0c83e50e1981250ac81687db1dda1ce4803859728921fa48418a95149242cc956917d0b4225a494f8e3323762ab48f0901515a6437c39b901d251251ac9aa9349142e3d2481790ad21464e9c98b923d21c238747be8fc31d264ae451f8ea915423cc4a229431154a3ccca578d3f20f645ac8b68e2527564f046469063271e305ca0f90990c8218f430987f71726394c83c92cf16f62de493f824f04b249848088e4923d14e3ea1592c30b424e3c3f2907d291a382ca134fc3a856165c5568a9521664ab48be85a112d24a7c71991bb1d264ae451f8ea915423cc481687db1dda1ce480394490fd2420c56994451492478480a8e2528622a9479994af1a7e2e2c83d916b22da1cdc80e928928d6)) (q (ReplayFast.packedGroup 3 0x404c8fd907d28363e9c3f287f7007a02e49db90caa3ef50ac8fe87f91ec21a143fa867f0cea4c9c8038eed28ee51247b187e9258647dc8fd907d2476473ca0d87e51c7e00f480151f78fd247dc3f64f61a00e3bb4a3b91fd0ff251247b18f611d9e4c9c8038eed28ee47f43fc942b28923d8ca2e87e923b234bc1dd87e323da1cc43fa912b21de3f3c9268f3f1dfe3962697cecf1a5d44ae776900728ee47f43fc942b28923d8c440912b0f6a4b42993d0071dda51dca2e87e923b24c9c1cc838f072a41bc66f87f70fda05ec75d91ac9a5f401c776947723fa1fe4a248f6328ba1fa48ec923b1a5e3fc4993841b21dd) (ReplayFast.packedGroup 2 0x7eb23fa1fe4776900728ee50ac2cb92c328921fa49938f610cea1a1433f93650fea38148fb83d3204e1fb42038d4f02f233fc8f287f71f260bbc13c8d211dea3dc2813ceed23ee0f4ca1591fd0ff23d8434287f50cfe19d48139327200e51dc7c894491ec651743f492c3262e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa000000010000000121002000000000100020000000000000180100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa000000010000000121002000000000100020000000000000180100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa000000010000000121002000000000100020000000000000180100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 55, 56, 113, 128, 169, 180, 185, 188, 220, 253, 255] 0xa000000010000000121002000000000100020000000000000180100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

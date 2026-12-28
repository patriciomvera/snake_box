import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb255d2b8)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc2b837) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1328b4)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd1d9c336)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13ae6e4da)) (leaf 0x1ee39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x5)) (.fork (leaf 0x1e61cc31833) (leaf 0x14c868))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc357f23c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12f65727a)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2444688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x104151) (leaf 0x13583a)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x145e84506)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1b42682d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf55e3258)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba56d236)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7a0ec1a833)) (.fork (leaf 0x18622c41803) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613424)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd95ab248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd619431823) (leaf 0x140e7a284)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea1d439835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f84e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da394668c5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x117e2826c)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14be9051e)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23dc738d7)) (.fork (leaf 0xda1ac3282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb6565234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a844)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xea1941a825)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x10ae0e264)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd5da4246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x5d03a)) (.fork (leaf 0xf21d439865) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x103145) (leaf 0xff5f725e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc6d8623e)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f27c)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xde19c2782f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbf57723a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13c8c8)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xea1942a845)) (.fork (leaf 0x19226444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x110619268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdc5b1360)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x142e7e4fa)) (leaf 0x1e23b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xce595242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13866927e)) (leaf 0x1d239c63867)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11be3026e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1468dc)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb4561234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121e3c272)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1021e42c839) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x123896)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4f01e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12f8ae)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc4d82302)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e440879)) (.fork (leaf 0x19a2b44680d) (leaf 0x63e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1448d8)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf75e725a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xbd5732e4)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1722d41c835)) (.fork (leaf 0x13224444809) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10e615428)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x141e7c4f6)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13766727e)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c668cb)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1378be)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe7dc838e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12c8a8)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb8569236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x125643484)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x20220438841) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10c611266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13f677282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x7506a)) (.fork (leaf 0xea1cc32855) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1005f93f0)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13466127c)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2ec568ab)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1368bc)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x128820)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149e8c288)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 2 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023fc70881)) (.fork (leaf 0x1e61d439863) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef25c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc157b2f4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb215c2a853)) (.fork (leaf 0x15623c45883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12689c)) (leaf 0x1762cc49833)) (.fork (.fork (leaf 0xd219431845) (leaf 0x144e82502)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1dc39837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x122894)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x139e6c280)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11de34270)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12a824)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x150e9a28c)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d53a8)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb355f2bc)) (leaf 0x110197)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1398c2)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x10960b264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd2d9e33a)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xc3d802fe)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13065927a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xde1ac33863)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bd))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11361f26a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x146685508)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xe21bc3582f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xbc5712e0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18624c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12581a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d42a835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x136e6627e)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c678c7)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11b806)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x124e42274)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x2022043f841) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13e675282)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6a054)) (.fork (leaf 0xfa1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc758730c)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x133e6027c)) (leaf 0x1ea394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe3dc037e)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x14968b288)) (leaf 0x1ee3cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e8ac)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc05792f0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12c651278)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac2684b)) (.fork (leaf 0x11e23445883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x110e1a268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x144681286)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x15222414809)) (.fork (leaf 0xf21dc39837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcf597242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x140850)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728e3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x138840)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeadce252)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b435865) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xf05d9256)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb5563234)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122e3e272)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xda19416825)) (.fork (leaf 0x102a03) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10a60d264)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd4da2246)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1418d2)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x5702e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfedf625e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x11f88e)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e8cc)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc4087f)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe24e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xda19422825) (leaf 0x148689288)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x110a1f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11d80a)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a64d276)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x19224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1348b8)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14267d4f8)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14620c11803)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xcd593242)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x137e6827e)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11ae2e26e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf45e1258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb956b236)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126645274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1622b41882d)) (.fork (leaf 0x12622c41803) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ce12422)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x142854)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea1d439865) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1308b0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x134e6227c)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc5d8b3)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11762726c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe5dc4250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1458da)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023f460881)) (.fork (leaf 0x1e61dc39863) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11e88c)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13d84a)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1962ac45883) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x111e1c268)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xea19431845) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xde13c1780f)) (.fork (leaf 0xee1cc33837) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd159b244)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13a66d4d8)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xecdd2254)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1478de)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee5d5254)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb2d5e2ba)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x139842)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xea1541a815)) (.fork (leaf 0xee19c2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd259d338)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13b66f280)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x85)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xc357f2fc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12fe5827a)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc32863)) (.fork (leaf 0x19a2444688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1358ba)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x146685286)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da1b42682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xbbd702de)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xea1cc1a833)) (.fork (leaf 0x14624c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x10de14266)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd9dac248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14167b284)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1ca29451825)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13666527e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3946a8c5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11862926c)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc638a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da1b435865) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb6d66234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13a8c4)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ae0e41a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd5da4346)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13de744e6)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x6604c)) (.fork (leaf 0xf21d439835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc758723e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13365f4bc)) (leaf 0x1ea3b4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17e2ec4f89b)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe3dc024e)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0xea19422825) (leaf 0x148e8a512)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437831) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbfd782ee)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12be50278)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe15c27847)) (.fork (leaf 0x1922a444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x110619430)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1438d6)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc39857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xced96242)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1386694d0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11c63126e)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea5cd252)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xe21b43582d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12b8a6)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb4d62234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7a0d416825)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd45a1246)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x141852)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x5602c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xfe5f525e)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f80e)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e84c)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023f44087d)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11462126a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x147e88288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 43 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf7de825a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xbdd742e6)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x20230440841)) (.fork (leaf 0x15224444809) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134838)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14267d284)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff3fc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x121892)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1376674cc)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c678cb)) (leaf 0x16625449883)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11a62d26e)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x129822)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb8d6a236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x125e44274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x20220430841) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10ce12266)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f6774ec)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x79072)) (.fork (leaf 0xea1cc32835) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1346614c0)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc5a8b3)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x116e2626c)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1288a0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c516)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x1e61d439833) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfb5ef3dc)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11e80c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x19623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11161b434)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x145683286)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xba1340e80d)) (.fork (leaf 0xee1cc33857) (leaf 0x151872))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd0d9a244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a66d280)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb0d5a2b2)) (leaf 0x10f195)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e635270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14785e)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148860))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11a804)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12163b272)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1021e43a839) (leaf 0x152874))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b414)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x123816)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x87)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12f82e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4581300)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x130e5a27a)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c440871)) (.fork (leaf 0x19a2b44888d) (leaf 0x2bf))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x113e2026a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x144858)) (leaf 0x2023c4778e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xde1ac3384f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12d8aa)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbcd722e2)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xee1cc1b833)) (.fork (leaf 0x18628c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x12589a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe619431823) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe3fa)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xcbd9031e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8c7)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13783e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe7dc8250)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb7d68236)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125643274)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda1ac1682b)) (.fork (leaf 0x2022043c841) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1338b6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13ee76282)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x72064)) (.fork (leaf 0xfa1d439835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xffdf83ee)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3945a8a5)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13683c)) (leaf 0x1b235c69857))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe45c124e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x14968b514)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023fc78881)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfadee25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12ce52278)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c2884f)) (.fork (leaf 0x13623445883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110e1a432)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x101163) (leaf 0x144e82286)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19222424809)) (.fork (leaf 0xfe1dc39857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x122814)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1408d0)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728e3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1388c0)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeb5cf252)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x15069928c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb5d64234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12363f272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x15a29416825)) (.fork (leaf 0x104a07) (leaf 0x153876))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10a60d418)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd55a3246)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5b036)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102145) (leaf 0xfedf63ea)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc658523e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3345688d)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe2dbe37a)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x148689510)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x11d88a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c848)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19426845)) (.fork (leaf 0x15226444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc214426849) (leaf 0x10fe18268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x142e7e284)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18620c21803)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcdd94242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x137e684ce)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a8d3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b62f26e)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xda1942682d) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf4de2258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb9d6c236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x126e46274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x720dc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10d613266)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd8daa248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x1428d4)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x610a212422843084)) (.fork (leaf 0xea1cc2a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x101dfc260)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba354668c5)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762744c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14be9028a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e478881)) (.fork (leaf 0x1e61cc31853) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc2d7e23c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d8ca)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x20238440861)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b7))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x111e1c436)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b736c)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0d40e815)) (.fork (leaf 0xee1cc2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd1d9c244)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13ae6e280)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11f637270)) (leaf 0x1be36c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x152e9e28e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144e41388130bf620ca288c5650671143e22f850d83021122285c2fb11620bf21f4cc4107d2310a284cc8708de3222283c181089d141664b83551931140e2db85b5063913b635984ec89f7178446e85e689f322ec1af44ed8d620c720acc159109913ae3db87bf10ae0e741fe44e98d021a0c43344e5901e205443341df9556077c55644e38ce623a433844e18c2a1fe43ac44df83f621420fbc1f710a1137635a831c81c7038c2b58856888f111c42d44db909a03bc214814e895b09fc25644d9909e03940e844c9899217fa26bc333065e0cda0a9c1531099135641087f70f7a20ba269c85b0fe6203425d44c98b8a130e2e184b6897b19d447286788977216c3f588f30fcd12e63a5874d063912de342867f067112d640b885a895f1b8425744b38e261c3443344b186ee0d7c173c2e705d20c6a257c6e5067112b613b831a87670e741d988571016129a255c8a90b8112a623f8442894f184c3ca875a894b110c251c2e305c20c6a250c3a30e92215a24fc2d1059a0c6a24ec05b014d0fae13c83ea89370a9c1558336893332e466443b987722c3a24bc3b9161912561dc8b0a891f0ee4584448d87722c1a1bec37d1445122e1be8a2089130df450f448786fa287223ec37d14350e661cc8a1488ef0e64509447587322842231c399141d11561cc8a0c874b0e944fb4451874a27d221dc3a513e510d61d289f088670e944f7443187a22682217c3d1133d109e1e8899c87eb0f444cd43f1876a25fa1dec3bd12dd0fbe1de896c87830f044b043d78782257a1cdc95107ae0e6c4a143ed87ae24fa123c2470c36215a1f5c36f06bd0f9601e80a687c70b7418d43e18a8e152443343df8c221e5431943d3868213d435184ee87932c843148b2287732c0c0008b04829f053c42643b7852e011c14f407180e2213a1d2c9eb068e27b21ccca09141603c642680f1109d0e564fc888f13f50e365128a27022f045c426437d942e0d2c50c400b801627244eb400b87be0e541e889a3079a26541e48985077a25d41dc838d07320e941db837d0016331c66289048017002c489437d86fa24821dbc3b712550e961d2893887330e644a4438d871a25621dcc3b912cd0e561e883cd076a0ef41e089b5136e269c4d08991132626244c0896f12c20f4c1cd83951282250c49e8931042e24ba1e9c95107a625321efc9b9138d0f5e1eb892d067a24ba1ebc39512610f4e299884887a3265c1a48998879b0ed41e48982876b0f341e883b507360e544a98955129a25044a1893d126207cc49743d18782258a1e6c3bd12e10f261e483c1077225921e4c3bd12e50f064ad800312b90ef64b4834112d50ee61c683b512ad0e361cc838d128d0e661d28399126d0e961db83a512510ede1db83b9198a330c48143b9801624421dbc37d123d0ed61c6839b12890e361cc838d12690e661d28399124d0e961d283b51986330448043b58016243a1d2c37d12390e6e1c6839512650e361cc838d12490e661cc839b198232fc47f439b801624321ccc37d12350e561c68923072a0e6465e8cbb11f50e660058908872b0df448b438d871a0e5465f8cbd11f90e56005890a871b24641bec8451229002e420890680130024466800a86cb0024465800a86ab0024464800a86a30024463800a869b002445f800a800f0024455800a800b001443b80068697001443a8006869300144398006800700144388006800300044378002868f00044368002868300044358002867b000443480028673211c4218862866f21144208860863b210c423885e86372104422885c8633002c41f8008862f002c41d80088623002c41c80088613002c41b8008860f002c41a8008860720c400542f1903a002a177c7c700150b5e39c800a85ab18c400342c18c5a001a15fc62b000d0a463008002851b15d4003426f8ae6001a136c56f000d09ae2a8800284d3145c00342678a2a001a132c513000d098e288800684c3143400342558a16001a128c509000d093e2768002849b13ac001424b89d2000a124c4e3000d08be2708006845b137c003422b89ba001a114c4d9000d089e25e8002844712ec00142218972000a10bc4b7000507ce25a800283df001c259800483d3001c258800483cb001c25780048357001c2558004834f001c254800482f3000c253800082ef000c252800082eb000c2508000827f000c24f8000825b000c24e800081ff002424c800a81fb122400440fb886a002207cc395001103de137800481eb09b400240f384d60012076c269000903ae133800481cf099400240cd84c60012065c261000903261178000818f08b400040c584560002061c2270001028e111800881430884004409f81f6001204ec0f90009024e07b8004812303d40024083819a0002040c0cb000101fe064800080fb031c000407b818a000203cc0c3000101de041800480eb0204002407380fe0012035c07d0009017603c800480a701dc002405180ea0012027c073000901360298000809701440024049809e0012023c04d0009010602480048077011c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf4a09bc85103f222640fe4135909604d4445813689f713ec428408586920212225c44b10b5110e221885a889b113442d45ff800e17fa17bc2f710a91e86000860486a30d443e5475b8eb6215a1aac355103d18ce002863289230d9424845e38bc621422efc5df10a11b3636688548e77000411846cf8d9e2152273c00309cd0d361a6873a87b30f6442b479f868e033a17ac2f510a90be617c885485f70bec42a42ff85fe215217ec2fd10a91e761a0805480530cf401443db87b6215a080c34b020105460a8884c827704ec425479b826a212a098c13110951e2609b884a827304e44254403880621621fec3fd10b11006200885887ff0ffc42c4557868e155a0e5c1cb109d07360e6884e839307244274225800e08920e7c1cf109d101620288588ebb1d7442b475f8ebe215a2ccc599109516562ca884a8ec31d8442b478386ca20ba3c0c7e710b51df63f5885a8ef7002441947778fc6216a2f2c5e510a11d5e3ab88568eeb1fb442d47598fd2216a3aac7e510b51116222885a83ff07fc428453b8a7621222f3c34109dd14d629a88488a7b14f442445378a6e21222f0c5e710a114e629c88488bbb178442844938bba214221dc0090925109e42b87b707ba18621e0c43b084e278c4dc89c9139a26f41e0808f934a023c4d344279392109a099c13310951d4e16184d70601138627088568e9f1cbc31b86788de70e8418d46ed8dda1bcc433474980920cda39cc40310b11b5e36b894e884f109c4e845098a123232396c50919150e361c6897a8d8b1b144c5404b806e012c14c4725836e22440dd472196ea0ab45bb46e7978e1b9c5e440eb852e03ac14c471b95d20874573471995762a5c54f46f596ea1a1c5bb46e38dde219a1aec35d11120d9a370c5ed0bbd1b7e14f887b05350f961bb808d07c9134626888488db721641d685fd88520fea296c85505860dbc17f415782ae213228bc7f70fe6219a25fc2c306c50fee20188b507f510be42b824308da0f621f8c84f03a6073a1e8c42d0212101a10ec21d0bfa212210ec851043a213a1e6c851040e07e21dac51710b50e9607085d48733212c070820d0265038e19e84be81c30384071884a872b1a8c34f831c86fb0cc4196886480170e5436d837d07320ef450383a5085e0fc400583b5079a0f444f389e9137214b44d289d9012e25da296c97f13261b7c4d389db131214b442446df9342263c4cf89b3138627244e943f187e226bc4dc89c0885f26e421789c313aa002c4f446db822228c21caca4514861b6c519839514691b6e1de8a0308ee122c228c111145d0ef622886db084e27541de842f13891b6e4f2842713922742213c3bd137227021e0c39b13550ef61cd83f113610e6e21386db0dbe0ef41e086d707351b7e1c6897c8db71b144c646d79092252c268894c8da72bd40038af68da32cbc0028b308d972cf413e8b3e8d9321245fd873717f9108e21186c910ae31743dd8c5e8847212c62e842318bd1b2662e841318bd14262848c8907ba321a284c8570a12322422e8c868a13142442d457b99520d94655443199620024659442f87e226cc21886c5079a26421f8c42f0af60e341f8457b8d8a263a1c6c97700ce25e2088ca25022228941c688510af6289a088c84b144e044442c41c7838e213a362c98700e22622361cb6f17062e145ba8b7716d222dc5b046c190aa0b1411c82fe8d7b0ce41a483368d77216c35086568d731c7438d88668d13000413a86b885ab1a2416a46b9847608c216ac68d06710afe42b82d5057e1d6a34ec0f100e2071a336c8550cda23bc368469790ae1d74471875e8ceb171c2e284e88cdb1b2442a45c78b8e172c25b41e1857a0acc19b41dd909e073c0e3806d066e07840ee88648123213c048866b80da0cda334cbc71792155437a88548ccf216c3f188ef0fd50f8e16c83e283a30744427466580ee01ac0da445d88ba198e1ee88568893112442d44618642039c1934117822e15ec42843dd8ffa118442d40f782fa05fc18d409d853e0edc42b83dd07b203dc04e46578ff21cf43f6409d813a0cda066c0cd066d194e204841510c906e644181b88c9f212c084884b01b2056c09c464d83aa03640dd464982fe0152322c3b1075e0c6a31dc40b082e2192318c8550c2a1c4435087f90c5518be42a86cf11c61b42128c8490a72094429a462d89360a62315c6cb10a9186e22c839d089d18663ac88568c2f07540e74091838e0734048860f83ae0cda2fac5f50702180e03280a68c0331043cc8c428bb71bc437b83388bab06d443f81b88827104c42c45d38e421cb4433450788fe141a250c4a107f9168e250857083cf2aac0f38aac8b3f168c2cf88668b4f16842d3886689bb1adc26e45d18c7a0c722e7cc8f090a3242284cc8719121424400885482ab224c0aa45c394c229da2dfcaab03b62ab22dec72f0e1516ce36988548b6321641d4859b885215c20fcc1f910a1165e3c488e50f1916462bb85758abe155a2b9c85907f623041ff457187f621622b7cc7106a231ca2b5c8a503f1158e2af831c8aab2f1c19a8bc88aa71f9c46e87ec89d713ac42c455197322eba2a4cc07069a302229fcc930a7d151e1ce84448a0b141464e453f8a0a326a285c50b10a914ce3c9879110cd1466409880d10cd145e22688a30885145635a850283f721440fd88a103ed)) (q (ReplayFast.packedGroup 6 0x1a5a47fc5b1109923f62bc8577063923ee26280e291e700b43014873811221ca237c2dd011211ba3cfc0d302061e7a457c299115e0a72477c84f03ae01b40e548ed90aa13d440584d491d315dc2ba44d590aa185426a48e5867212dc30f867a8c23215c3b0875f0c22159c19c42c18ebe0b0430c48e38e7e1d0418e48cf8c121e82466c40f1141228e39f88a29197084443248c9811a1922463c47f090a1dda462c16502d6135a461c205011a05ec10048bf863603dc06748bb8f2a1e5c19c48b389fa13ba458c3a3072e0ea442b87fb0ea922ae10e821b0bc522a6425815f006e04d20e8c88305f9055642781cf110a07420a9c84d02aa054a452c45f07bb0f743aa47cb84f2022c3e548a38c1613ca450c3fd11361012379c39f0de5180e10686029133086410f886491232154437886300c2142a447c5f90bd613ea444c2390e75041e016808b020e00a243dc25d0e75143e287885a90ef216c23f844310eb065c0ca831a90e7083402c80a690e317e42f485e290df056c0af84d690db03a43cf486b9096107c06f886982622254099486382b6057c19b486180ca0bda330c243083e0a5a32dc65b0cc21862324c21b040e0414100446f80de016432443dd87ba11bc42b485f909e03940f181ca90bb212c01b815f0f11214e425820d01a604ca3e6c73d0942103c42b47cb805e0464014471f8a36179a1c3c3870e3e21523a2c28905160c6a38ac7450e8e0c72311c7450c461e821c1c715070621522fbcbd517ae15545dd8b9d174d135642a87110c550d9638b83650bee1352057c0af110202a23e4cc23186d1f1e6118c32891f305c5f9848e8f7f2f345ef47ad97462ef23d5cba3176d1ea65bd8b908f4f0f245b2474396a22d92369cb5116d51b2e36986ca8e6f2ac4563445588aa2a6a38dca8515351b865428aa0886710cc53b46d19472294a088c11114991af651c8a4c8b2315ec3e68be08af712343e58bce891b12343e48bb8891b12343e38ba4891b118c3df8b9288c70fbc38d8b7c87df0f243688b6687930f241f78463091a2c621e4c3c916a50fbe2b783ef0f5a2b7a2b7c47d0f562b2223ec47d0f522aca23ec4550f4e2a7222ac4550e862a1a22ac4330e6e29e2219c43308fa298a219c11108aa293a088c433022228ea043c11510a2042408d86e1109501561a0808700b6064402a4509857a1a2c34982b30d790f5e1a387470b6a16421cdc39b139a0f5c2bd89e088670e6c219856f139d108e21185088daf1b5c28447e788461f9a423c6d70fcd211661f8c4e908730f46274841987e313241fcc3d189920f660e8c2e90773074616483997d6125a41bcbc517b520d65e18bda90672f145ec483197862f62417cb99176120b65cd8bae90432dc45c3481f96e62e1a40ecb71171120565b98b88901f12245ae43b995a60ee2400cad507711ff65538abc8fef2aa455f47ed94fe2a42005c00b14dd1fae0058a6c87371fac1cd89ac8fd726a44df4431994210c2245cc9f086111de6508ca488a3327c65243bd877a295a1f6c3bd14a9002e1de800b14b10f061f68a3c877b1fac228848b08ee0f041de8a048fd70fb452047e987da28fa218cca30861141664a85048a13321428447e799061422396cc810e591f8e63f872c8847316c21146d798b2108a364cc550dad1b1662986c4892f2fe424b449597ee12522a4cbf50a921b2460045498a9230323e6cbcb0f972ed43e4cba10f8f2e3c3dfcb790e372d8c368c3c9169d122658f8488890f2c742434475963611d2365cb1708c50f2624686cb0da22c541e48b248da31b4459946cb8d962d021dccae5077110d6571843487eb2b841fa46d395ba0fba246c7ad091a1b4c56d871b15d51b4e3698af88f5b2b143d5caaf0f532a643d3ca830e8729d439bca5f08fb292c22ac111146d10ce4ef83d6822315ec088847d08aa27f44ee843282230444514457b939615be4d489ba871b24f41c6449992760e32218c499086215ec6574431886232da24cc4990ade15ec656456f886232d2211c56f18de108c632456f8ade31e236bc6d718da108c63146d78ade31da362c6c518d6108c63046c58ade31d224bc4970d92301224bc5491821125624a86c9180512562a48c0e891f123c3648bfe891f152460544898912123c1e48b2c891f1b4459d44898d962d22243c48709120f2459544898da22ce2243c6cb168d11d623a848707922ca2243c6d1166d11d63658b4488c7118c23a83c9164d11d63688b3488c71b2c5a143b98772118c38d8af288c71b4c5804435892e10d438d8af0886b1b4c57f43f5892a0fd438d8aee87eb1b4c57e43ef891e0fbc38d8aec87df1b4c57d43ed87da12241e08a0108e90fb60888a2c87af0f5c2438463086a27fa1ebc11114550e361fa86c5071a0fbc1eb83ed0dad0e8e1d1874310ad1b8e63387c518d119a65f8837917dd08c639b8848819b000414f83b7019a08c2264c0070bd21322252c85b08fe1292067c347022603a40674605978e2f2433486e289e7000432086250c090f36428810d079913be1a084f309dd1e961a0805900a906e60ea80d9037219322bac3470ae91e8e1a0806f00a919261a086488caf195c42d4617909e039430b45138682016c16480548013002428942e590b60b9425443df800a0f7a1fdc85b0ff61d143f243d387f621620fec5290b56) (q (ReplayFast.packedGroup 6 0x1e0a318c0650c6127ce3fc89e693e322b417d49ef8a5614a418e49ed90aa090444049eb87061c4417d49e990a214ac4f1488190aa0bfc44082f893cf21541c0806505f5278e0ba812d13c621424efc9df10ad279642b87f90e7a277a099c84b083204ca4f1c5ed11fa177a4f0c5ad0ffe1fba4efc75b11aa1d824eec003067e0cda099c039026518b6139862c93af03440ea85d4813b215c121809c93ab1fec3f749d38172082405249d181a608340d949cf870224724e6c63d119d272e10981b280f301e4067884e938f1cf44e2c8170fdd270e2f1821d02b117c62f685f10f3527065b08b7f17021bd45a68742925b147449640a9814e017405446c1858602341c7896c83a30b1411c81d10d81024e0d98093036d26fe11f829e937b0b1412e88888a2701bc28949bb8f760ffc139454790b611642a3442f90ae103c21749b793920e6a4dac49f1281260628f8579116b133c47d4295852a22d414e42f590aa260417a49a390aa01944d1846d130322e417b493d88be0bda371c34b067119a6371866913022e145cb8b7f12790f064bf8a49109a212c51a89590782294453249378dc624da36bc6e30dad20e63348838891f2604334848e8d8b1b8c36245498cd215223f4c97f0fd11b2e4a286ca879325fc4a2838d07922daa23ac94508e911f64bf838d08fa2b32243c945090d203e4a2880e87db25fc1f649b392fe0f021dec97f07790fbe4bf8945071a0fba3d3c38d12fe25143d3445592fe0e3422a448d871a25144bf848c88c70e344bf894508c62e42088c38d12fe04422b7c97f071a15ba4d8c38d12fe11f4563443392fe0e34219439b92fe0e341cd47ed80161fb2423c6e3108d108e37184228fcf1b8c3f346c98dc61b2241ec981107920ee4c0883a892b19a424a44978cd22fb424b49af930230624d6c9811835047e42a824306de0b0c17b411d823a047c18d45cd8b7e2ae22e4c5cd0b920ce246fc3391176187c3c540ad8f8a15c2055c0ad10f202aa0c8c62503211b3e36688df0d9d26ae35386a9063901a63fc8068913703b419b415182a2226c0ac486b909600e4106886a93532dd42848b768b7316e449149a790b210b408c8570934b0ddc01780a6855700bc4574035855600d414e427b84ea09ec18d49a390aa019423682f4897f0dcc25f413790a2081409b450d90b611fc28649a190aa0dcc285496190aa2e7c2aa89608b2f22ec39e8596933f1cf445d875e933b1c544bd831c83ff214408a821b03fd266e309833893330e344bf8a490865265e32189958e521c2a4c9c06500ce18aa43fc0a910fe02b2265c4cb0982038a4c8c85908320424200498f80be075c0dd495388da254a2eec8510bba179428f8502931b296c4ac85a1109525963718c3b12ca21143f386c912fb14143f1853f12f9262e2cb86270a661f0c3c249898c6a18e418e4987811a081409b498584f213e61bb836189f20d824bdc8570ff21fae3058618801725fc3f58985148e260c4bd800a930b0fb4005498392b228ca4c0c85918260e8c60a497f93f203844fd497d994e10c24bdc3c1077925e6425802d082225de06f813292eb02344a0497387160da24b8c95b122e0cda4b7c72f109125b61b983688f731474290831c842f00b401441f3842e07cc29a402b805600fc01444078852101a2cfc7b90827104c42b425b84b61cea2a1c73507c21c9c2cf84e68a83150c2a0886692d710441fe4969850a259e1c7835c927b2e545d68bbf127901a639e878080af01a402b41f790a2086c0fb49659892312c1f48c311869254e032895282e3296c0b88a5c92c7292435e446788ce12424b0cba712bf2eec5e8439b93720e6a24cc0b90449061613d827503090e3624c803d071925765aa8b688b3b296c2ce8a5c808302ac02080a692b7215403083330a15256652d816314b90d165e38345179104ee425833710c600cc09d4957984a30d24aac4510915254e06f81b292a3116c22745db978e176c5e443db81be0f6a4a7c5b304c618aa0c8c6070f41061e0c78191063506160c28187063525362748350929718543b145598ab2155a49ec8370bee20e45f3883b092a24f205ec569109502de4ed89d9016e02f419b49498aae0c724a3cbbf17a9015e02b879c8cc721641428662928b2c441228b1283ef04540fb4943808a041a4a0c37306bd08ae2ca822b0b3124fe0808336927b20fc60d8937127730a449ccc39189124de42386c90a0a1f8c228853f091524d65448a9e9143228442c493389ee1b52498c45f088924be20883d08cc7198c42c492d8a02179a495c859022a15c2331c115085a15c2238c4710cc524a642a84f709a9249e348868f10cd184642b88bb0c21249642b8419109615a43dd875e9247110c23f884e92430224045831a848f1f141ff4245848e091442a491f8f8a10b4338460d8c1a13ca48ec41900720a5a0e6c1cb1126073248dc197032a1d1248cc89902ad22360ad850887bb11641ee413b90961e6c446813a922f2154120832f05fd166e084859a922b216c23f83b48183030405f88649227216c23f850e88bb1fe442d845d03021122488c49311b2178a0c5c18d03161d12487c84f03aa03940aa490d91422132485c10b063524260388534920f215c43385330f621d72482c5f90bf614ca481c2510a72092445d420184360802480c58f0b16) (ReplayFast.packedGroup 6 0x2abe42c841911412aa64278a97154617320c1c183109d2a9e046837706bd00de01b8298954303c40aa47258c1e1c9254ec481087529a623f8a6895371bcc1fe4a998f6630e254ac6410c860c724ffc38113fd16ee2dd8a909217215c3ca8760821f043c48541b983722a52164c7370d95015603782c900a92a56307833700c606ea442c8570f2a277a194c329110a0caa0f1caab03c62ab2548ca810b7e2a245024a8781be2a0a542c39d08b60f6a541c20d131d0dd61c0837494f3036c3c44a7788360ffa53ac859073a129a06bc0d7019d26de04789b68eaf2a2c54f875694df1cbc33e4a6d935e2db22a3c459073a151c453844c87b7215c20883da94d711fc163850e94d30e7416d89508b5716a42d5831c944b0e745124a6390aa1c442d94a61821a239e20c83fe8f1b1e2c473878c94bf038406f861894b3044c08c82e686eb215412189a286d70dac1ba46e3867e1bc43714a5796ea07845bb4a2397061b0c5ba8b770f7e2d5434585c912ff0fd455a8aca928b2dd42bdca2316ed027e04f83368a9301fc0e34323864222e4191438d947e15244bf8945071a15ec5f243f5947e0fd2244ca3f09111b2e51f86ca886b28fc21a4801947e20021dcca3f07710fbe51f83ee8f4f28fc3d34463947e118a52ac855066e135c11f82fc8dc71b8c19b46a5881e2162129c2530e7502be01980ae85970b2c352885480a70cac029832084070dbc16183688403080c1004a53850a24ee2168572905b2d545b786c3102a2e5c4168bab10622efc0288bd5107e284449d893692ab216c41586ad0eed23d63738bb2910f11b40d9484588e21fec0d943a3874621623e3c41b081e1a5a0ffc85103fe221c0fb45a594b6169452e47bf96ea1a4c5bb47578b7e2ad22ccc41b081e1d5a146c22b051a16623c3c45709211e163c288f50f0d1b8651f8c310dc22ad456583f516aa2da45bf8b95174e2eec5e881cd0b2230e4422871b0e6e1b2c3a187a90f561efc6138c3518961b24211850512aa14fc39686c5188a311c3008c210f8d293e3fc89c6949b038439e84e0949717ac2f98866874b29141d24a47800a0ce22bac7470ae929160ec81d310c9073e07881ce94870b7c3bb4a4182aa07540484a3f95b2084c56b43bd877a29245284a3d971a0b7c5c549498e2a25224a0c2cf128128ee42b85690c2a28e63ab8a3791ea1862518c4710ff20bea517c5450a960ce221bc471086e1df2516c065041a06cc4cdc89f0361039e06580e705f915ae388838313d603b417b449d8636248424e451f881e08ec14b451b90ae1d6c470875e82c3146c28f831c810b05840ae886480bb1c1c13e835e809f0174035804f01090ede1b78243076d137e161838f1335081e428808d040e21442b584de933709c44cd46078c0e0e543d0420182f60802515cbd117a61b9c5d987aa945301940d9437586ea2192513c851040a02340fc499b86de0d9a441c08d130905be42b87f91176267c4f285651335059e0b3816f09ad0bfe42a82fd11060bfa512c85b08b6112a3fbc7f7152e2a8a507c8570ff618624d6c7110d421c2a48cc08d0a4a177a482c249045214f2481c85506fa219423282f8911b15a442580e10ace22343c4483d90922414481483b909a0cc4196886f1231150e2668542892f125c41e4475892e20ea1fac3f508e90fb61f68a68877b0ef4535483d935a20f22c8c9ad1855123e2a48bcd17c912262478945071a25fc2c84487890e25142448b5e93e7121c5ad49af890e2d622a4c549135d12565f484948a4f149c42445258a4a21224f3c1ab141d267e4cf8856933b267442b49bd840a023408a8200924b21542368860924711c44f3407d88e227ca03cc07d00f1064631a819080d301a442d460d8e7e183247fc11711fd166e2cd8858921b103c49248cd921a21622d7c5ad10b616bc491487190e22142311c6b10c451c7e2d584f50e3d223e44788508fcb216c3fc873d0fc9129e42c827911990a0e253885684b70a0c12d427784ee0eac4de492d8d5e24b2511c68b03c21a4c37146cf8d9e21520a8c1511099244648888508abb16a42ae85770aad228e2d584fd09e21c7a34fc69f114526364c68a5c8da31fa43684a21902e1dd250fc3ab075a0c6a50ec5ad0ea9286e42d8645088928662af884a942f1fe442d46d58c2a202c36a4a15821a212a509c85b0d32205c034425b8756096a508cbe70929283e5078856884310842484a0f9176159c3ad48398ac2155a028c8391075013e0278051036d169e5e881cd935e2f8c2a4407794b6169c52e4073839a213a035c06b00ee06da02ec05d00e606da146c28d06712836010801f016d0aee5ba82bb16ed282e30587a0856f2ddc5ba82b6916f2dd445b8b768f7f1efc24745d18c7e174245ecc211849112e42d8445117a112a504c8490e5e14d2503c0f5066d281654f8ab4927726b449d41e78066057c09e41df83ce077c432460f83aa183a501c039041a0292500c2cf08be113a479c373011623ca355c6ab0d5e0c724ffc02f052d27f6428882b063a140c29484928c370b1c23f861a93f7205c32b49f9875621ea456c0d30279172655585c915590a6e14d88ad0531271625c89c4808f011c02480a4809703ac02549f789e60c72025c04b066d27d65ea8c4917ce30e424a87b3935a30a2085c84b021604ca2f7c5ef0f66)))) (q (q (ReplayFast.packedGroup 6 0x26b2596c9f316d92cae019813492671b9449949cd91c6273418e4b2988be0b1c2834b2594fa20bc49c446384f2118a33ac55b0aad111623887f90889122e40b867488a311442454a2f93b628bc4ec4af587361af2568cb8314f52b2622f8065036d03064ed80c113b125f653e897c8c7b212c10681af026514a65e08bd4856b14a458742af948a0ad415746078c7a05e4303480190a2062451344879002121a1dcc3b9090d203e400880e8a0b0ee440744778a0a11da228c50508a120be564882e94fb2b245d64a7b95922eaa1f6c3ed14f90ef61de8a7c886b2b4421a4a6794ce29ea579c485109d2b3e567884e9483290442745b98b6e16e2315c62b10a92a1657a885a8c171cfc3054a7395e62152535ca7310b529a6535885a94c306045344a5394c221624f3ca5310b126f60f289e683a3074442a43a782f626f206ac3a701a907d629281f493032a1442b46398c72260203cc07f00f12af655e884e905b20b44b047578eae213a365cb5708ab11543654b0f8e222652567ca9715521d5c565cacf159610d45874a3d88be28b240dc9db13b22c9405b469d8f2e15b43c641039096040c42942018f1a1e3c40d869c820b041410049b193621b2a310ca3d0c412af654b8756855f0abc3074621895e22ec310833888fb140c3bd43f588fa0fd2538c47f15c524e64188bbf00a22f5450887379862215c60f86011271115622a85bf0e6d188631086130c65257e4af84948f1329c455e8604827304e443c878887830f0453d4acd97022b32150c37705412c5e4ed89d9162e02da593c9db13b215342a7851896232c443654b25800a28ba345c61f0d150e3624b838c8f2b1e5430f878e81ab040c06a4147828e071a3cdc9e70f7e19a20efc6cb03be1cda0aec15d0f352c8e2c88c3896432dd43478b7696232c1439b47bf96ea2ddc3df8a3c938328d4425884d1492256458848b7959a22dc4e04afd96d22c62249c525011a124a19dcbc717920cec1a1886495a72d8437a8afc88f7216c23d8ad2963f28443718bd487e3213c10c83f0963b2b3c21a4a6594ca29ea43dc27b10f52c6e229844e96332dfc56644f984e213e2378c9db13b202dc3788b17869628ba58ac3e111752c4e5228072808f011c19b42af855e2912588c6bd0b852c3e4d783f50b9d1bde44f81c88af72db440a8551169a2ecc5aa85cf16d22f1c5e486690dee2dd45b688150aa22d345d98b550b9e2da41a2857b0cd12c365d989a912162bee5c18831159201445d5883f177e2bea445c1b5111606da585caef10912c262e18a8a960f01c4039446180e611843074b058b861c6a581c2c30e5b135c33546e3978e2f241a286e28a7f1cb429f49458e8625143d44b0196ae2da2371c6f70dc52bfe38d82c8837f2dfc5668ba6837b06f40df83208c571fe43154afd96d219a257dc9f5126d19ae195832704ae19aa57ccb69153e25fc5aa4af795960fd24becbbf106e17dc0288a11107e1ecc61c8c490d9225f239dc2590e752bd6239845308911e1e10787868adf15bc3654939907e1ecc49c893695e718543fc894e95e331043cc8c42905b2ea45dd8a2b105a2f423cdc20b0f352bbe0b0831d0b8f133c07140d5832a0352261c5c709852bb6017802892a3128c4a84aeb84220e243c34ae98a021c7a573c80b0c312b1e563885686f70dec2484a3f8e861ea2345c68b147d2b961bb8296943b216c3ff8a1c8a8f216c167854695c7243c0484ae182f6213a56fcb75124e2dda56ec21b109d2b6e30f868b0ce512a616d84a8902320444334ad9829204d256bca450375293e39a87270a6527761a28337067f2f1c19f8bc88ef71a6452747338e661dea4cfc4d102b1242e5e38bc9068a27742ed462b8c2a18aa2b3c857035607942b3899e8f43215c309890a8c17182c31287a095ab121423f865683d72aac0f58aac95a70b6c1da493190b60b3c4984a9386920ce253fc2c307d5229e45383388f4f1e9c3d44a71978e0cec5e44a3f8cee234433d4a3d8d160ce2416c55517391f8e3f1853e8dc30b6c4b445cf947a173c416438d8b9e28f4370408f947a29c4047838c891328f40478a71091125962e789648cd328f42e78668933329c40478998926f173c49b47a9947a1ea21e4ca71011e28fc1e4447d811e29c423e482f947a20ba2a8ca3d0aa11e9e0478a710f4d11560478a7108a9123651e8a71011e28fc2464111811e04422b7c08f14e215ba4d8c08f14e226c2219c08f14e210ca1cdc08f0735170e53885c28fdb29c43f6400b94e2002c53f8a928a0b173c282453f8b9e14fa566ca3d172929f65388a7c94f729c453d4ac9947a2e5a1b5c36b10ca0e2c1b348a78c3e239446886768ceb189c3c744c38cea130c274444d90b611344538444958f037c22d83d888c70ddc48e43ef94e228f404783ef0f5221b4231497d8b9e1f9c4be4ac58302213a55fc47115760bd255ec00710c921164228abb8ff2019442a4ab78ac2283a559ca71011e04442e1898308652ac642d87fb14390b2e16586a105f929ce3ac88f71485281e03a8049140d0e4e1c9843a94c7213c0778154879f0f2c1e782f6918b1854531488781be221a436c8b716c1173e2e7884e87bb2a9438c41f5843a07d42f14167918a059c1be41ed88b2216c23883dd11f21d620f5c1ed03d60cda06ac0d510d929c6538818314e5) (q (ReplayFast.packedGroup 6 0x2f545df8a7b0d862d5c164871b137226622d0c7e916fa2924528458d8192198a2c3c2131395160627c8285085a269c2b8811307c515364ed854d13b114462ce8b0c89f30a9442d882b050a259a152c2db054a0ec41d78285071e2dfa152c2a5050a10b42b88a59134e20ac022828110ee213a200c0e1117d0e4e20d8404860b202c0a542ed86ee08c41b342a585b625a2149c85711761d7c3d08510808b0a1402288488297215c3db8a3a808b01140a583a1109e0314331414b808a0e8c122814b10b6215c3fc89df054a213c1d387930f220a4c35086bb11f2204c2da85b70a461a842798a9511fa16f444784b28527213c2df8a9702960a9402282ed029a2a0442d885715aa031433189c907361fa41de8a8d15462ae43f687fd074e2b0458e84870ff223e40c1807f07e201ec39083a3048a277c32b876f18622f744fd8bb30f221e643c987970c0211bc5ac8c7b085a259c4dd84f909be18642928b9d0526213c2df8a9707361fa41de8a8d15462ae43f687fd163a121c4098183183e17cc2c689b9164e0a3c519899912c61d5c38d8af7059227cc5ab881f0d86154453d8831177e01445ea8a1118a21cda149c3050b0231441ff8a33082a0a4c4b18b4d135e16ec10f8392860b213c2df8a97029a2a043f483bd151a2a8c55c87ed0ffa2b0458e848710b6215c3fc88f9030627ec5d98601183e31ec27d821d1492243c528890b16fa2a445c48af7169a27cc62885ce85db052c5a5885a854b213c02280c5054a279c2378b58854b052c42d88dd10ae284c5d9824513ca1e443cc87930f2e18043fc8c1f18a220ac5ee88271046213c2df8a97008a03141d18c7b085a0e9c2378b4b12ce2b045ac806905da0ffc4dd8af30ede2e7430c8c3101c215a454087ed0ffa239c5a88663052628cc07b807f169a27244d9828f0a0a0e6c1de8aca851f213c5e3890b0bb6181418281d510be04041f085eb0bf216842ff41bd8fca2b540c18072829b216c2d687ff11f1051629c82511629013e307804f066d011642484a7109e215c122814b10b627943cc873d171e27ec3fc858703060e3c216846f16a206f456a814500860114070861908361004089814d07c62d6a022c0cf00890516427814b10b6215c5a8846f0e7a1fe41c7842d028a10120dec14b1696216a0a2c245085a106c1478619054a038406188be808b0e3c021804507c60c6c5ad84610cd6030c44981bd028a01b449f4587885a2d7c427858701ae11bc11d85cc81af05f406b45378a7a234c29b497d863603dc06b466388de17365a8831a8b0f052c5c7884f152e31ec42d8245085a215c3fc89fb0fca1cf43be8bb30d42198c42b89e50ede30c45ee87910c021cf43fc8c1f158217945a785f30b0e2a044dc8a49164e29742df87ed136e0fb43fe87e9151a29445518b7d0b9a2a4458e8af7090e27cc390881f13922acc38d82c916ae1b0c4178c51132225f45198b429723215c3db855f0e8e13825c7c14b10b610b441589a70ae2044c1f1896689b72d6418d804509b52e360b483369717132c19c4b878e3a2e1a05dc0bb066d2e2631c8b490a05272e4cd89ca93f7216c34c89fa970f208c3fa8782946f215c4ef879316e1166651b859897030cdc24d804305492dfe490837706d12d6608c8b5896fb258c5bdc98314c92de662886c8831b06343d24b7390ae15943cb875c809f017c02744b1818a0ec4258414b82960ec40628921050a0ddc5a882e7071e0da25b8c857120e1ed442b8907100e18620a5c14b05b624544274ae781da183a2ddcc1f10ae106c204833b0b9e2bdc54885bb15cd2b2e4b18a8d15522a4456544278abe109c286884e888f060423f8446962b1e443c98b1491cf042447345e3909e060422584a501d2033c0d28154849f178c1278a0896d717b42d585de96cf06044274a7194e2213a5b2ca89140b281457b43d188320f42575c41515d5258e368896314cd19ae011866a96c71eec2024b5383aa2d4a2acc56d0ab12d7e08b857096bb10b44d38b590ae1161e2c385850c312d6e30b80910cd703b43354b5982260c6a0a5c28506ee052c062843f076224841c7836882972d44142842d0ae21014089828f109e060423f838f08de0c6c0618233054a010c0a5814d14812d4e06e85d496a301143e5416b871e0da20b2c16502d60cda258c92109612d3e2d685ed0bc92d2e35082df12cd2d263a5819091f31d6447c87548bcb177c46985e4956b2ad421a4b4781b20cda5a2c71b136e27025a1c3c9163121ee43d831a88d32eec5ab8468968322ec3ad4b3f966226141d783b11241081e53d8bbf17aa081a59ec03d0b8d04ee00d8019003a04ea59dcb83105d1e2637a8b4c8267212c106813285030a0439d434397920d0c3c44b39834e176a59bc82f166d25de1068976966f2c644be4a9b930a09e4044808b153511de144839f07f911a65b481be86f711a41bd443188ee10c259ac4d1123d2b66268867286db0db44b94a0183022802150c41905410fd654b83f4854300e4150438d90b221341c6884f075e0ec449083f307f2212c0848ad908de191256cc84b005a2b6410b45bd8a4616f2472c4b711ca133425e438d90b221344258109109e06041c6846f0e8a10641fe4b3397a212523d7c7af0f221d82598c279155d0e3606980ce840f28441c6410d90a204341034b2f8462) (ReplayFast.packedGroup 6 0x1c663f4884d149229445be416982d221320f8c213030607c42ef466b9096104406f8863021204e2029c38f04be014a1d6c9b70fd229445328abc87570eb41d5892082bb057442546079892167e36486068b372164084841108ed165e42d882b0d421d5221acc1f1649072e42780e503aa072c0e48183115502b6056885904f10d0e3b78c3084d7215c0d587970fce165a056c82b109a09ac425884d015a2aba135c84b10b22cfa0c8c84911762c54266853882c30d0c5e3410590b20424212840b07fd02b61d1882b11ba19ac3cc885702c21854425884d10b2042405684290b360eb41ff859f0ec21dbc3b487710f020b7c1ae823109c61344083831b08de213a056c799074619ac63d882b11ba02b40b0884b109a21646288823186206443e8826b15820234082884e8323215c30a83a30f5e180463d86f516c22ecc60f884b109a2f7451a89b3077a002c4ac8a4914a2299454787f70f02213c54b8aa910922724593839b13821d5c21a8487104206444f98b6d11062e0c560882f15a62d5c4dc845484df10941ff426b939221244278b610dea28d44d983bd109621344ac8a4914a22994547839b13822a2c552871900161fdc58e8487104230c442b86011766185460f810917ba2a5c3ab8af713e62db420c8b83048e20bc3ca8ad316ae10344de8a2f137211520c8caf7074e2b020b0c84b109a216421688e6815b212c4268859015a10b447340ad8f3219ac425884d10b2042441588dd10ee1f643e985b1119e1a640c888570c2a212c42681090b3e18643b087a1109209bc31386990e622064056878509c609ac26684cf02c2217c18e48cf914210fc1d783b105ba0dda43bca1310ad217e4598338903310fc1d783b105ba0dda2cdc8590756166a3f3c26d0eb51e6642c884b109a0424270841108ee213c3a6c46f0c251cee54b89b08e671cc427f86dc827304e442546bb87460e743c0466b909a1fe442b886a8cc72ecc56946138de625f2303c7e70fc611422ffc8550d4623b22ddc625119d05c652d8a5d109a05c45c6458192420dcc161835e8acb216c40b89548aaf060c09b44fb92ee212a270c84b041a25e2021c15f0086054a233c84b09ae21bc53c441d883a119a24dc2cf1485111e2088858881b2a044278a970b7e2bfa200c525011a13ea01ac28500690c16182885686f70a1401a433b91fa2d3a147c85b0ff20a3a175c503118d0aa631b8b0e808b04541ff4035808a213c01a846f073e2d64460842d07fd0a0631c831c808b213c022828108de2d72153cb53009d0846206821106f50a3e38a875484b30bac350844683e7060442741bd8e9a155a064c22b0525026642b8613110900d601a884880db140c3aa403588020e8c42b85bb10b61fe4064804506ee213c04c86bb0d422bcc3aa818300da095c12c866300fe00d442d86a10c72159201ac0350c1e29040de821d00e2148c34f8a09099e140a036c5bb10b610041d188570ff2032404c86a10eaa16dc2da8377109e0e9c0228581006a0a9c06488570b76216c3fc86a10eaa060c2da85b7109e0e3c216860f037a01c40368b81121e087434f872f152a23f44fe81f3051d0a9e02282a709c102662dd8857019210041d189fb1766180442d87f918f6307c02280990b762d2c42d40998eaa28743ba818315e62e2442785bf152e26dc3f483bd15022a345518ab900161ff41d38ac1163a121c5ee849b18622d441bb8721169a0aa42318035135e28cc4b189851392314404c841512ce137c1f18b9d00fe0cea2c0c8570b76216c3fc80c917121d5224dc3ad0756198a04cc9b9136e1fa41de8a81151a2a8c55c800b0ffa2c742438b4d08c60a5c4d78a330132207c4b189d91522266457b871b16aa0b2436186d3166d100642b85bb0bfe216c064804506ee2d44427846f08020a0433188bf01d203442c083470d421f9456a85b711de126c2704581909e11bc1c7835d05b22d72270c2950d3e2a5401e88fd051d0a0616c82808803215c39e87b70b02138416c84008b03215c3db85808bff01145a8884f02fa03dc1f182808b9f154441845cd8c8a2452154c40905521b7a2ddc5cd075e0ec42dd45cd808a0e3c16d837706d21cec0448b5c8b770e3c16d8b7e8b432064399458190ae1cec52688be8acb216c42b86150d761f944f2873d0ed6181c28144f98be62e1a16ec92106bd0a9642b85650f2e1a5a147c69f15dd052e42b8b71100628da064c84909f21604152885b105623744138823019213e42c082a510b620ac46e88271046052c4f383a102320f8a064cb51139203241d083e2819301142318a3313660ef4005839b12c62a3c3fb828506ee00d45a88b4d01920e8c42d82df18a22f7463d842d10ae307c3fc8a130c0201a45d9880d15520b0c16e8af307c6220c4078b9d16b201fc1d6808300f62b044dd83ff18622c743d08415081226bc19d8567121a28bc3c88799051e26e44cc428f851e2b3a19dca97109e2a441f88af70b9e0cfc19d821f148116364db896282970e8c42d82df18a22f7463d8285085a215c60f87f9142601a43db861502962ecc406884f152e13843d08b730f5e277c54082c315e6038451787990ede16fc1d387ed173a1ff4560858d00fe020c14789c907361fa41de8a8d15462ae458e84870b422a4457b89f30e42239c40f8a330aa220c402887371422))) (q (ReplayFast.packedGroup 6 0x216c13e8587036e01ec0e981d9114215c421588f90fca194c03e832d10a9089e47c885a83eb088c42d88510b6e16d454a4127824e2152063c73d144100ee111885b10a215dc01d85b7152900ee293803b10a2031c044808b0006088c42d884f10b21c1c1ac8703069e07d41d186f30eaa215c23887f90ff62aec42a8a310102020c4eb84d683eb213446c857710b6213c4f88a9511f2215c2f388f70ff2248c0388855118e072c26b40c790a2213446c8577022e089c111885b109e216401d870706b21c0c1a9827d0a4e092c42c80c707420e7c49040c78746214446c822310b6213c01d87070e060d4c2938857018e2144111885b0aee16dc54a40c783ea1d543bb87f9090a215412685e700e208bc49080c7102e0c8a126c8510aee2a52125c8cd16be1f14214842b084a19044f88a950a06215c2f381f50fca10543e6807110aa1ddc2b28485064e0c841968629148a0724078878b117613f4424422f81061522111c27d10a2088c4268577109e216401d870706b21c0c1a9852701160224424864513e22a54117884910a2213446c884f0006133412785d7125a179c038847f03021182117c5b90bce13f412589148447216404580890c8a13bc126884f0302088c001885110b200ec383870106b21bec3818353069e09f4293822f109e21441ac86410c86140c48a422f9222177c42682130be6228403f841b109211142fd8915052228043178849099a000c0d3884f0ef61cf423087ef00e20bc4482853d07c208bc58a835089df215c4f8884c86a31f041a8429195e61cf43f7424d8446214442c827d0bda213447688a113d2215c20d85690455088e427885914c21bec01d8859049a199442783590e06215c23f8a01076a18bc13388550ff209841118291129d088e42887070e021c0c13e85270a7a088c281885710b2149c277884d11420c742af89d48ccb0ebc1d88920849b213c42c827d049a2134476808b01121914125424d90b209341d783b11241093642783591229092e42c88a108362ca40b78854813f0a4c42a407f938e215201dc84d10b2027c383807f030600ec1ac8703069e092c045884f16ce03dc42a806704720bdc23888f8836b03dc427409f80fe2d9c42d407f8076216412588551262022442c803b13e2215c12588550e0e01fc381809f0e7a229204fc859007609f445084150812092c42a807f00ce0d641a782f705f208e45ac857108561f34490884f0e0e1c0c07488c707e20df203fc859011a00ec12688510496215449885b5152900ee046885100760e8c383870310b2022c04486f30c8a2ac442b403b8076190c03f8001124101fe01d88590746023442887070e0601fc238806d075e248203fc03b10b2023442880670e0e0d64381834f00fe21641d7892080ff216c281808b011201fa040c08b00ff248437980c510ae1f9417b406d80da216a01dc3a3011a2144033870706b21c0c1a78013001e005c01d88590de61914215842510ae216c32086430a06213c3aa87e508e228c442a8331065a0c6c07b807b036a06cc0e988ca807702341ac834f0a4e1c0c383807f00f6020c040800f00260d1c1d1806704fa2a5442c8573049a191442b87551222216c2388a31043a1f9417b81b50cca03b40ab803b013d178e47c885a86f709f41fe424b93d2212c4f8837b0e0e09f429380e113960934046808b13fa244410e88a10d4a178c42b87f913960234045824d0a4e092c38184ef06820384383835904fa2354488884f043a22fc39e88f905262d9c001823314e1178e2f1885a93fb212c084813286f709f445086430c82215c38387010e06149c4fe808d10a2140c4ea824b09de1cf4424885106f6215c3fc841b0f8e1fbc14987650ed61334482867293fb0d6448a884e93e309f435288a093d309f455749d990a223f45b549d5811a214428188570ff2106c4ce871507ae1f1c3b687ee846708cc12949cb84fa2a54450840f155e286442b49c788be06044dfc85500ca0bdc17d809301da013a4cdc745128124be1ce892e910f091417b45dd843608742ee88488b87037c236899b110d05a64dc89c91092170c4cc8a5b14ba16740b4881a913716b43fd877c825700f414c40f590aa08fc4df80f505fd049e11c82f6815704ac09380a680eb21541b9805b138202ac17d80751135270642a837300b60bda12dc23904b526c620c829a912b215422f82cf05ed13ee427818107e1053e12282fc8077055c01d814e8263212c10680df09f6225409849a780c6264619982fa92fb24844d2831a92f3215c2b487fb058125de428882b0b5a27a45b549558b5a1fec3c045978ff2165a49fc85902260ec41e948ed90b2103c1ce88a089bf20ac26f48d38ad21fec3af48bd98f616444fd88bd12c9233e6248c390f6628442aa8bd4858b2154162823905f91eee238845f0ef9104e3dd841287fb216420d83fc8dd711c43fd844c8dd31ba43758866837b15dc0de48778e7a215a42fc3ad15ed206603884ab00e51f9e5e981cc857316b44ea42b1937a0ce2157c24505e9075e0ea81d7055e0ac415c83368fb32cac19b47d3841a28a23d0c569141d13ce25c831d09ba13ca3ccc15b01ca055a3c2c7fb0d5a271a021c84d021210b402147718852264220ec63713590966350825910b50e161c2841c8ed301841bf80b501490be642a89f105f1) (q (ReplayFast.packedGroup 6 0x38c035884b10ae00f4260808d013e04b41228645087e10e41f289c0825b0d3c55d81b4808304ac42687c50c86048442c8279027e04b41c1817510a204c41108849099e2bbc427822f109e010401e80930c86216413c8175045a0d2439a884b098205bc45d841b0f4a2792110c1210496133c42441318242215c12584cf109104ae09584cf109104ae426813110a2024c02086430242216413c83830c4e1ca4125867102561064425884f006a08ba098c84d0c86048442c8093008209e41c186270e52045410280e30ce219f4095803d055a279c20d8419053a215c4258643012609e40988221022a2132110c24515c2027a090c85906261ca4313885104420c54090843d0c86205c356884d123e24ac0358a26887b04c442c431584f22162189c64310b215e44258419109a042411086270e52247c13c83fe845f215c356873d102e214419e87290c4e0e0c321891f087a13e4238885500ca0b0c237812700fa2d6418d832d06620c4c18a83ff07a608bc2048415113110f642a8065127e2254173845f04720bec1868b7e845b189c394891f10ae00f413c877b13f6060c3de87350cf2212c11683e50836163c5b182990bba10f40f0c61703c10f963138729102e1ab403a816e86b72154161877084970104049864301c600f442c827907060cf428f884d0e9a213a0e3c6f7038d04ae338867d01c60ab4095406b830601aa102c4cf109106d610280a6813f289c102857901c613041f2806700ca2aec3ce809e830f1e8442b41318f9a0454426412f902e0d3c46d8776812704fc0ba87b9109101d6049884880830104428864310b201d438481311092133c47d8a15025d04c6020885110b20484097c851011a21440fd8add1099024e39984ff04ce14f203ac6ad0e5201d43218175027e1c2c3dc884880eb2164020833d00ea0a244268851011a061c4274075909a0104428808d0dfa190c3138729102e1ab408a85571092133c48f85a310021dda035c4410eed0106321882b0a56092c03a804110ae21240ba812d027e18e4577884b007a111c098884c808304bc321882b0a56092c42a86ad132e1cf440b82b900ca05d4096885900ea0e0c3138729067a04fc106806b030621cc42780e101a6127c02088550306179c0328175025a04fc44a87cf048a186432f8b0a80830d3c238886105ee01041ad89211092031457784cf044619543e2867c80d714ac4cb820d0c86092c42a80650706189c394833d114a1ddc24d856b13d601ac3bb8181109d01ae049806b066e01041ad80891092191442684cf123e088a097c84b0c72212203ac85510561ab429589970706190c3138729102e0cf40ba812d11fa0884426884b10b2042448f807510b2205c356835b01120d642d185730ae2215c3228777069e060c23882eb1576217c18d4075825e21541d181b50746215415c80650c060834019807507460ae41068183109e21843ba843f00fd01d6452877709361914220809300e906d642b839d10d21dda097c7390822215c39e82b90c0608340978873036a0a24111487380ca06cc422845f0ee921a60c185ad0bcd2186106885508e20bac24f89be90bf031417b4853909623f42ca44e7899a139a0f9c1f314e11ef642c85e5006a212a004c7c300111076397841c88f7216c1d4847a8e6b09e42f240098e6a002221dc3910875179e106895289fb212c06d815b027113c627884fd0bcd1e9612282968f3b21540d381e5095e1a64366438783d207945178848823b0ec422083af087e248408e87a50e8904761c3811d0c6e1e723d2c8530f491e761d883af087e0b741bb462b8ed61d9427143cd896e12f21c3c3b1075e2484350898483f3099c1308484823b04741d883af12420e7442b8439088210fc1d181f910960f343de838706e618ac033879d10a701bc42741f990ae18543fc83050f6e18641bb805901c206cc10287bd10a104761d883af1242110421f83770f7a214408e820503f11ef61af87bd0a4621223dec35f06d220ac59743ed87da296c1de89b3146a28cc44e8a5c8193032442544db89b621323d7cb3f10b11a6e1f1887a88672a6c42c42b58d360ad21d6c43307591e66219885e8f17216c16784428ee3269c42a470791a6215a380c77110b106f62da81bc8d4b1e6442645bb8e7e16ea022c04510b119965a7885085531a5415445e591ce21621e8c27307a1175e20c88588b731ebc42b42a184f20a8223bc47710b1154e59888588a93231442a453790b61df4478875489f3154c42d4385842a0e12277c7bd09f1035e1d080d6890b14dc4244287850e250a230c5e510a111163538b4886a31a6c574406380c60be21a7ca2110b50c9e00e801902e10c8e011801f02e10c8613c885885e300e442941039096040c439831a83ef215411f832f05fd061e428818703ed0bae23887fb15762742148c82b09ba0baa127c4d70651093628b875884971a54587422390b215c444b8404842721a442541f590ae1cf43fd86108077023401d41d9953a0df2040c859073e129a01dc8590e0e0d64381852710a2213c111885b007607d42ef884d0bda022c04481d90e0e07d4426822310b20d64381834f002e084c044808b10b60e8c379875510ae11c455d8080842727c442b87e510aa08e4430885b08e223e20ecc92101ee184c42b822708e22aec42c8b590426) (ReplayFast.packedGroup 6 0x2a543948670815311644b8408f90aa01844c8407d84a214e4124833880ef15a4429403f8d6a1adc42888fd12ed00ee122824310ae22ec39e875a805309cc49d402786762142012c377004a215c426886b004a215c0bf80290de62134428802710aa1cbc41585230d4200ec0128857081e05f40bf84ad00520c6c11d829f0de62144291882b109a009c42a80350e5e060c48885f90bf61a840c086fb0e2600fc3f8892709661f0433d862907c61a2201fc82b0306178a01dc9f10e1500a64268851004e215401a872f1056148c0c189110bf217ec350802510ae103c0be817f095a0604017829900521f2c01d87f10bc500ee26887130df6249c25e4029804a215c207817d02fe12b40138855109a214401a802f052e09140758299173a2d3456085bf14920fb4005852310562a5c3fe8505136e068c58e89af16c22db440a85510e3204643978183122217e42fd86a11842060463d870b007619040148c5109a221fc01f887f01d6083406d80a8807f28cc35e816900fa292435e816913722b041f6800b10a2148c4158a970ffa14140d18b1d135e213401a8b6116da20542a8872f122217e42fd86a118f623f42f187ff0fe22a043fa819b124e2bdc5bb8b5517062da453d8b19174e2f0441b803f1766103437385010e862f5424287a908ea153c3d68a2b00ee12545bb89c90e5e2d845608851117a1b9c4968501091e1b1c242848d0a9e2c5c433861d0ce60bbc319407d8eae07c43328af7134a02a42068b5500ce264c1a587430da61b0c3368acd14f62e9c5e08837007e2ecc25786d90a96121201fc7f50fe2249c5bb8b19174e2eec5eb84750ffe26e44e486bd02d210343a187a90f5628ac24a87b312ca3094247834502e22a5c3ff87f115021034493874316ee2b343d485f70f5620b423a84950f662594612848f011e2f1c3788bc8804f009442b840f02fa05fc256824313fe0dbc0be817f095a215c20783b708da090c379842f033a03743a9402582fa05fc256818110a2060c39e80250636165c42a8239004e00940be849f02fe0c6c1b788511056060c39e818106ea00fc428852310560604426817f02fa009418d823903420dbc24f818306ea074419a83630e7a244410e8001095a227c35b86f90e061bfc47e81f10bbe0194141858708e211ac3dd8af300fa203442885f30bf217ec1eb855f0eda1dfc3bc875f08361ec436f8a4b124e29bc298834c80fb01f401e8aee80fb17d414b8295014a0d4c2048a0701ca0724038830f11120fcc1fb809b03b100fe3aa88a51576049a013c9cf10950096426817f02fa2144291882b0022009416f86a10d6e1ad442a819911fa07c4032897c804b1cf40be817f113e06040c1896f10a220ac3aa87f910aa0dbc16181f708e20d6c3bb8af3109a0464256852307ca00fc0138025066e0be42fa81cb00e21fe442a82c3109a148c268803f004e14d419b821d01ca072403e830b04050f963e5884c8333215408c884b083200c4454819909ae0be6425841902b604d2109cc391082181a0cdc719152e2a420ccc3e50426066c0cc82f887cb06740cf82f8834729241f68719151e2aa20d0c18310a220ac1ba831305be21540d181a107020bda1bac6a10fc90d8e0ce819f05e90bc6118872f06c50a0e1ba885484ab0bc4425414b90b20ddc39e86010d322ecc3508bdd0d4e0b7c35485690ff609e41af8367109227241c7839b16c21fa41de800b07ca214456085ad0bda23f4292800908c2223c41187db18a2095463d8a97109a292438c8a8f0fee2aa458e84870112022c2018c1f060a2d344d78b6d102a10d41d58c3108821ec430284470ff615a439e8283060a118c2c48593048a26f44f2814b06722c5434684e6888f28cc35e816915161d5c5678a9f15ee2e745118b550d7e20bc5b4879a88830c14064843d830e0914231443591422abc20980c888071bcc25343e58d42220a12ac2790e7a180462886a70d5223f434c8bb30d422f7416f85690bda1fec2d684f70b8209944ed85c50b9609540d38a9703ca176c1f286a105be15a42f687fb0b5a13dc2e0826504aa0d7411884851092133c4d5884d068e0d3a1f2cc1f060a2d344b4835d11060ddc5b08231109227245608461090a00241cd88230fb6133c4268a490e3231ec4d5894907da2a3c554834700161fdc4078b1d05ba26bc5b6881513722acc5458757153e2bdc5118b5516d20f9412286bf13f22e74618857a87cb2794483877316422c6421a434f930a02044904315843a0552189c85b0e7a2ac205fc4130b31028e238846d08b6215435085e2813702fc051899f0909025e04d809705ed0ab6426815710fa0562125c1810ba908be2ce8a9302e106260c48986815302a43a488ae8267212c0848132845b106c3e28402836b06d442d422189721592102c2c70ea907ee42d86a7051d06d638a87fb0a6d04fe13c8aa682631edc0c3412d8a4a0dcc1b0412b884a10ac43241218d0a12f206dc15b01b604f2053c419007203aa049c2cf0dd501163668067014d010632180930d5a1ca402088590e1620ac4268851022a023402281fa80831bf4020409f864626a2035cba7178220dc028883f119e24da022c21b109d010602083a30e7a215c253884c8083024c321812110b209e41c188170d5a0cf409587c5109a01040228115040a24ac529840f0836))))) (q (q (q (ReplayFast.packedGroup 6 0x182c594885486df213c0bc884d0e96000413e88a10836103c0c0836f12f6038406786c286df0dbc42a451196ae1b4a1b7c179109e2ca41d88001124215ea116c511045905e60bc817509ba1a7c306885506de019444a46cd84f20ddc16e46c788222b1a305c0810c15188e30486228d8724844c2411b8236213235fc84b0212106445446bd84f20722357cb3b0cfa179a353c08913691a3657a8b048d1308bc58245f595a217d433ec86d16d119e61ce847f12a119d60c9861a8cdb215c2b488090f6a0fda223c44714ce292421a466194922bd232fc4710ff6112232ac4d705f518ce1648171160918c61b9892484af29944c1839a849f0e3c00e8257049d18a6391870f0e15187658289830a39181e2368a2c83a3057c0ad81d08bf71edc4a5431190961edc18844c58e7a11ec42c43178b762aa2188c4c500ed0c2639486af0db90c1e4278a970b7e2a7c55a41e3969a2b442fa89a916d20c8c0f18b551612281215cc82706220c2418383170a320ae212cc6a110b6116c12c439b8736299c5248af488431fb42104493801616ec3fb8aa9092502f605e885882df1aa40b745f5970a29ea2f7cb8514f9179e5c2882e8ba72e0c53e443793e610da2e5c9f316dd17164d7843687db0fb454643bd877a2a322ddc3bd151d002e1de800a8a3b266438d44c193322a2a223c9b70da10fd64db87e887370e6c368425d8f6e111a05fc2c30981005600a825c80c7018c42a40a1817e215a04dc0a1013509ae0f2826a825f04bc42d42218442216a1d6c3ad07e90ad631b82b4818f031c42d44a98952216a1f3c51d07cd0de61bc885a83ab075442745b39136216a014c02910b1168e40485ee83f7289442d41318262215a0bbc17703f5168639a885886eb0dd442d459992aa216a2c4c85b08fe065c171844885471f1415142038e82080a11bc17d046d141631a85ba85df27241cd871913920e6c3f483bd0a0a2b041774505909a21641d3884e888f15a445d861510161d8a1dcc63713290bbe17783b880ef212c2f6807688431fdc22343b98772108458e4493963a0ee2223c447077110865478aa88827104c1de89b70fd1104e210841288f32b04561882b11062162239c39b0fd110864278859074e2132209cac1082614121f2c84f152e16fc1f24413952e213c00585bf0ff90bbe0058a8f0fed081e1f68a8100162a343fb41cf88f229120d1c73d05dd020604086a1109a1eba09fcb19071226a4191845481031a8404088591105020609f884b0fc21f6c35086a90d4e0b7c42888fd10b20d1c13c898515d60d74044808b09262b14490838b07221914426821d109e0204450847f10ae10241eb8a45039d04fe09f88590d42220a0b4c473163504fe3508859027e09e45a68c5113560cf42c48b61146626cc1de800b10961f743f087db17ba1a645d986a90d4e0b7c4288ac111fa26141ae89b701121494249838b0722258c32289e3043a2134524884f152e068c2538a8111421af42df842103021ff44078b1d15d6243c5448413081205a45ce8a4514c60a9448589a9040d04fe4d5884b0d521a9c4c484c50b32216409f459990a223f457788488b131a842c488588b2f13a443387c10cf5081e4d784370aa220c45b68b83040d14463e285111099033611d80cc8b2701944e8458985b625a22c3c8591092148c29289848af70b6c4a0891b098115be42a832f13d90f6607983d88adb13a42e9867a8ad7215c41c85610eda1d7a2abc21d043624422a7c855058607da172c6a105c9152e122861508c514ee42c84290bc914e6291882b083914d61c784be8a23104408487388a0f16fc16444f190ae1fec39e81f5067223844de4229845219c2273c8b71631136631b86b50b751086322845f0a0d0fce00b800f0026216c32283f287132c64566886d0e8508561c482150841130614487451242016c3d1422d845a1d82248c81712a90dc602d89a0841f11ac1078371092112e642b87f90b7105664268159166a055a259c20d0c99076e0ed884e89432f1c3778bc8893f1f0c2fd88290b41084e3d9821283130624428449b82121284208873d10ad123601c841906ee09e4075444795522c7209fc6a105be04fa1eac24515c90f2e1e583d515c90a8e26882a309c50f9e35b84f084bb10a450f825d07cd018e26b8063066d0ab6156884c872729dc42c4223956e215a05ec8570726088c05e83f685731cf415c444186e60b7221bc815103e21b45b64435936e1af2195c9af10422db42a88afa81db1d141ae40cb819603b419541f183e2215a217c85506fa22021bcc73d0ac909fe13f89fe808b16cc1bc8044881b019c31843f79472215a105c8570e7e1faa057c37d09ae082c05c80ae87e7216c43a84a887cb2a8c55c43d196c21bd457e43b78ff22afa1b1c2df058e29aa117c5a5045d0d4e47e894886971914594424f8586093a19dca810b7e15ba187c5f90a750c2e42c842d04e617920a2c145109105be459816e85df2bcc23f877c855b03940ad82ac84db12a442d425387160ca2124c3230a2104862668120845308a433d423781d21e7a101c56d0ce907c63b088d70eb9076621689ba83ab075426c41d1871e2c0a0e5caf3086d07261c080390cc1068642a82c3122d04be25c812e82ab12ac0aa419b846e094a0ccc273109a10b41e88b5f109505fe136878c81b7) (q (ReplayFast.packedGroup 6 0x7a4472815480b70c8442481050e0620ac42c842b0f8a1fec3ea86a110aa204c01c841902ba016c06a808109e2146c09a87910ed6058c2a0856d0f5217e426440af90aa166c1c28921063602bc1b841558d7a03520a8c85b0ff616b411340ab8156054202dc85507020b7c1c28243085e0df416583bf00b60552134c3d307562612116c41904f226141d58406804f009c0c0884e83fb307c5d9855512710556399885882472dec22340f1948e05c2040c7170b45009e2688081004e048c42c87cb02aa212c42484cd099e213c2b4885904f229d41bb82db06c211fc1b3852501120e441c58645114212a42d7844f0836102420a873d12f605bc22988fd10ca252407884fa82ab216413c85530962118a091c123099a2122091c02709a22124267812310b20e741d1869f0b56148c427880b08fe07f4427847f10b20ec41d1869f0b56148c4058039078a050c18e8561076608b42f688fd0aba15642f080f10672087427b8154845b216420c8039075e0ddc3e5810283fb212c2f685690132054c18e88fd0aba15640788339074e13dc2f084ab0629048e01388490246212c2b485ed109e1a7c26785ab10b2202c23f815311c60c7447e834703fa046408a80bf094907f642782e5045a12a20a3cc1f186219a40288b7516ee1cdc15e8b1e819f042420c803906ee09e40538297048a26f4067414390b2042420c880b068207f425680710bca050c09a85f10ad2054a0a1c143028d08b642c882b13c229d413c83fd0ad5054e27a81fd09562c1a091c85904f22aba013c027099a2122013c859109e215401382cf0246212c2b4838109a209e43e583eb011219143758a751142028412286d0804f212442a82c7109e11fc32f8123109615a442c83811652054c2d6882b00ca10e417a803b07ce0e9c0bc802682a729a442a41298646206a092c435160a141a035ca33088e212c5a684c100d5048e42a88590246212442788550102216426883c5058e11fc30d865f024a09e442c81790e7a20ac2d68855058e148c08485fd083200e41c088a1139e029c1238439048a023c4de88630be2270c07888df0c6204d2092ca6910a9048e16785530252168206ac1090bae00e42318279091a09144d889bd0d16033e19c834910c604d205fc82b0cc9020642c8081099a2122040c84f0246134409286e11092133c1fc8849023e020416d80cf075e0ec405f8440819f186c182811f02120e3406781528103020406a86788103042416d8081075e0ec4366408185b6185440584a90b5e02042c3873d02f212e415c822d09ee22cc53986cf063a1c7413486ed0ac20c421fcc84b14c20c12188c5e90b8108b64de88bb096e1844116837b114d0496427812310161a7c09285ff0622048c1fc884e8623212c188830511c60e7412e82e512510fe623f84d110920b6c08f8539088611bc322412589a2186c182884b08fe212408f8539024a1e2a1e2c08d0c9104a61d783b107f21102092c3f3075e1e7a091c855059e1344427861b08fe197c091811f08ce2ca442a412390aa212c3b9878b07460f12067c3730ae21ce41448125024604a4067849c88cf0ebc1d8879e878b21541b9884b0f6e15a430c80650ec5047e1458106809b212c519859d0d1900c642c841110aa090c25383bf078a047c296885d009a119c01886f289db216c39e84ed092105ae1b98921050a05aa3dec389174d1eb6528825682a3134407881508f531f14216867a8f4b16b442d47a190b61ffc2d68699102e284c27c88570746129a377ca970dde213a3a1c4c113062c22195c31709262c74195443d95ea10f451a41e3983e2d345368a97109e2e7c2a8883100a21cdc5088bd5177e078c2fa81ef0e862a7a21ecaf51466160c21e402990b620ac014830b10ae212c189857709b91e162d6882b0f090c1e58483068f3f248428986448f3b0a14497406b8f3a01aa181c30310211e7654f86e68f372c642f7478d83e211c444346f9965a1be23bdcb550ef517d64278b4d14da17d43738b548ddf2c24377413f86fa2682035cb9f16aa2da43bd806b09ce04fc2ce84548ef7172c2fa4055858601523b9c8570f6e21541b985690ff601941fb8763848a22523acc85905ba0e844504433869e21620c7c859081e10ca02ac975119201540c787448eaf216c4d5814c8de320fc378406b90aa2e7c035475390b21bac48688a08e971ec4383400594660e6c4258b090e8613041938323000a283419b474990aa0b1c58483270646117c26b8881047e018a3a1cb0903ee08ba2fec859075217f239fc859073a25aa39ac3a3155d1cce2568aae8b67216c39e85b28e4714fc62886c48e3709140c3471990b616cc3ac86b70e2918d642a824308b20bda311caf30c2e0242270c6350c45043e425831b021e138204fc51d05922d3451f809f07dd1c2e16d8366808f00e420c80a7008e0a62384c4731492294237fc66701021fba37ec84f152e16fc58846f995a21c8237bc5bf16c91bc64fa859e8ddf2a7c373c5bf12fd084e5df883317aa014450882128dbf046442646dd88ea084a36cc3a30ac91b4e3738bb317751b46032893c8c630f9c01344fd9096104427e41e78212079a054c84b10aa104427e80a88c1718c442a457b8a4a0d7a1b7c00f10ea033a0bcc17910ae2984427417986de0ec421f817900021b321b7c84f06de) (ReplayFast.packedGroup 6 0x76c5df8a11106a1b72021c2c3071e010c156872c83d30bb412840f18b3a169407841db976617dc5df85d30cfa17ba0e8c43702b61544109416396c22d545b48bb30b8a29b40ad8551177e307c5d9883500a2058c33441b5949210d43774163983e215c04b811115e2058a0d3c659097904b613a812c82c71b8c378415b96c22cb40aa412d8072107c11d8ae4811f0dcc16181d102be056c0e5808f0259057616d82df029905461698204829f2d5c5b484e6828f1e243d3412d849e0cda091caad03b62aaa08dc0230042295a088c1a703561efa05fc1e903de1efa04bc0190036295a002c05510b20424013885b012e0014425814b10aa02fc1b9806502260b7c13c835d05ba08e418682fc81db0c3425f808901d90016013885b012e015442c81091096052c05f8a33023617b42b481151582044c16f85ad18f62ecc424846114921f5c21a80050f6e1654088400598a221541b989c912d22d842aa8bdd13720fd451984470b76212c5a682ef0d8610cc002827707ba2c742e281e2817f042408d884b10b6045405f8848812f009c02d809681570e5c2534097804e015404b88590212046c42585ed1466111c2b4811515820464089885b07ea2ecc1f180ab004e216402a8097022604641f1885b109e1cf42cc876f10b209e44c283ab0ea502ae61886010e7a0c4c15c8599109e2a5c18b84931046203458e80ab0f6e165408840ab937221644b4884916c22f7422385ed1582314463d885b169a10cc4c285c514da307c29284011392223c2988adf13b62cec33484c116d22a7c05541118866197409840ab8dce2d5204bc85910b61fec2d6882b010e1d541fd874713dd01de1e183bf1381016e42d873d09210156013885b00aa212c42c8077071e00d414288550d820b0c4b689690a4a00fc02d4077804e0154425885913720fd451984470b76213c424885b18f62d8426684cf149210d4628809705be052c42a8b9f06e627240558bdd02221cf409681230f6e1bd40fa814f02620d241c3832f074e18243a1817115820f743cc8b1d165a0554177865d103a2cec0fe86b300ed048e013885b109e01544258859109213345198b61099e025c055814b10aa01941b982df04f20d7409184ed061a0d1c16285808247009c42d884f00aa212c5198b611092133426780971372111c524843510b231440a5885506e602ac5ee8111025a220c56083f50b76272416f800507ba2c741778b4d0b8a051c5d98122828f216c0a588550aaa0b7c2d68c7b02c62ecc0f1412d90aa01941b982df079e11dc3ac828b0e99044621482688157216c4248523074e00fa04bc84910b2292421a84470ad2216c3fd85ad07ea016c189809710b6208c413805b17ba31444dc843510b2111c3fd85ad18f60fd4300873d142601a454b831717662034055842904d102ae61880ab169a0bbc0c78479183e026458e85c90b8a29b44e48111173a047c191898d0b3a206c56f874316762be433440978e7a166418b88171766025c42a806505860dcc1e784770eb20a2c3a6409782461edc28281f5012e146a091c855058615541b98bdd18a231ec42d8b4d05de11e458e85c503c610a4134411f87ea111c18b8b1d14da307c6188bb3152e10d43778b550d5e2da40fe86690bde2b7c1c4854d08a904465368c1f18622ecc2a8811104921bba088ca6d0ef62d545df8b69106e051a055c73d0ad21fec2d6844504ba17ec04bc8a30eda0d4a02dc85b1056054202ac30b09a2213c424802710b6133426788d100b602ac16f81b5044608b402a87d110aa0dcc42c873d0ff600e42d08419130a1f143ca807b09e204440328131029e0834501824510de025c0d7813c82230d2409a854f10c5015602d884f10b213440138849099e234405581b50446215402a8ac11392047c4dc83f5149229440918b6112b2216c2d68c7b02c60c5c2498b1d02ba09e4377812d086a044451a89db0a62244203dc73d0b421f143ca8859083200e42a9848d08c6089c122807b04d60ce41a48863041a04f2116c84f10b2134408f859b0e99088e42c885b0e7a1fec0a589ab0a960d1c2b0822310b2047c2cd874c84471d6c1118227015a16cc3b588590b42196432587a8844f21642318553018a1b0a0dac05b10b208b20a7c85500ca053c098416390b61acc0da40ab80b626e41fa84d1109e21245248a51024613345b08959004e216c3fd85ad18f6216408f80ab104e208c0b1885900b608b20b1c73d0b320c5c40b880d02c61cf430088590ff6152c0818a49104626e41fa8a5102460c5c00585bb0fee256451a8435060e121c40b8a971862314442c8bdd16c2154c0c78479183e1bbc4e48437165a035437a84b916762c9c365866282c7215402a89c91582124c58e815d0dde10d40888a3513b60e1c2a68b270bda15a4297853111761f043d885e10ebe15fc4a686bc82bb216442a8b9f18a22f7421b8b2d0aa205540fe859b0e99055656887890ef5040e42c84190aa600e40c78099137a0c1419c848d08c60d2410680c510c622b436140d586ee106401c8463018a040a055c0270625016e427884911a2133c266802710b61fec2d6882b0a461c640a886a10d6a1adc26e8855068e15841b9885900b617b42ab806511fa0f5c48c80aa80b7216c2d687fb109220ac0a887030faa1a8442a885909a616843e2805b03de))) (q (ReplayFast.packedGroup 6 0x272423985ed0b5a21242928a4914a2095c2dd885700762aa458e85c5006a2d84536814b0e7a16644068af318f61fec04c8601183e09e41bb8bdd1046209c6288c31109e2ecc161806506ce0e441c58055005201bc415885904f20bbc0188985011602242018305169a2b044e484730b5a21242928a4914a2095c2dd885700762aa458e85c5006a2d840a5873d0b32203463d86010ad22f74411882718a2213c2bb8579019e28cc02189b9023d01562f0888f043a2b7c59d866916d22d5402a837704f20b0c1b3838b07221cf43fd8109020a2abc4e780a7044e152c17980e90106040c10a800303b901565198af50dde296c52e8327064608bc0b6817309ae08fc02a830080c72e740b1806310ae1cf418285690b5a15dc2bc8043087a1bba031c88f15be0cac25086050a661d2a02ac46b08ca2192021ca5d0b4a15f40b7899c807700c442c806f005220ac4c2808b0112100c42b87fb0e7a02642b4852504f20ddc4118827109217b442785ad08fe1ebc38582db0c8a08c4450875308361e443c9803b03020a3427b85411032001429e403b85b6045c2ec805503d20642014c84900de00c462882ef186216b45608859176619942bb8579008621545cf855500522d84031873d0c0202bc60f808f158200c403788490b0e010c42a866500c616b44278029139211cc38482570b762aa458e8a970bda22ac0578c1f0c021cf45b08555173e292462882ef186221645d982790ee62d342e285511062033c5198af50e922a7c37385f516aa2efc0fe8bd512c211d424a883f0f6630e462486c90846114429f86c5188a30d461281cd17ba010c018806f1092215403187fb0b5a213c0d1858710b21cf405787730bda22ac0bc81510ad218c4012803a811f31ec18985b309ba2f744c289c90a4a11cc384887104ae023c2dd8aa9015a2c740e8403b90aa0e040fb86d10c2e0244001803a819f160c38d89ce815f010c14140ad983e11cc2dd8aa9163a29245a68a6d0b8a15444188051107e167c6248c390f6628445ea8bbf15a202fc08d822f087a1bba047c73d0ad21fec098865b0a36194432385a3149e1dac3b2867a80c7010c14188568053010c42a8381006201bc42486650af2045c2d6885900c6215c3fd873d00ca05440ec89690332061c0148439055d018e018806f10b22124139842d0cca045c2b94043806201bc42486650af215dc2f6884f0b5a21643ff8757135611fc2c3817904f22764476871f09ea215c2b48181103100c61778c3100de2b0442c8bb3109628d44ac8109136608b430080ad10aa2e7c2aa80311056137c5ee8c510f5e063c63d89c9183e0e6c2dd8043146a292457a404396120f7458e86ef03a100c6018806f0b5a08b43fd873d015a21540a8884b10b212344258039021218f435f8062806321640478bdd008628d44d983c10b7608b405688550aaa2e7c300884b12b20bbc6188ac117662614057884b021200c2057cc1f15522c7462887af18f606d40e8408f8086212403785ad0a4621c4424872f0c6e048411680810a4601bc00480ad10b2212c08480af035d010e116806f0ff616b442781a3015a215439e884b0072216420c8109109207bc04785f11156010a056c06f10b2212c20c8109015a033c4158255044d033e05688591096033c4c2808b01aa154a067c15d00de16b411687fb0e7a1bfc42781a3015a21ac425803910b21064084884906ea0094397805504f20ddc1238299123a2b6c12280cf0d2612f433989e90ed60ec43ad81430ac22a520aec30b109502b60378859109206a40568525130902b603780ad10b201bc424884b035221ac116873d0c2a12e43fd8bdd183e180451a89b3021225641778c31109e16b456083c110e21bfc2dd8a97155220344098b1d0d7227242d18867164e076c037884910b206a413c815d12cd076e5b086f509d21c9c41081f118f631445248af50dde2cb40ed8b5713721152116c86b10ad02be42c884b10aa090c1508687058609e408484fd10921cbc31b84bd0aa6168408284d1074210ac3e580ae8447187c33f83de842721541b982c308de035c4d18745047a11020f7c52303dd08162378b29075e0ec4490899a83f30ec41b741f18c2a01bc39e8859023a015431584bd06f607c20f7c5250a6906be03787fb00aa12f4340867f0d0613a4261883d09e214640fc835481532154425841102120b1c22c856f06e602a44488879026906a6291882b0839018e17c8062807f10a4043803f11620f4a0a9c72f024101be427806f14d22152037c84f10b62164116820510b2215c427885b0d3e054c0c185ab067a01bc17082e3094619141b781af0895054e42d82db040a215c42c82130232015419e81ef10921cbc34f8523109e24541d1880b10b611fc2b485ed030214340d4815300e60c74484822311d108b64c282db01160224322891480df060c42d847f10b216bc224864500de06a40394223843a2a82109c859109e216c109885910b6213c23f83af0c8a21d42c4806f035201ca109c91505c2128c43a836f035e112a102c85910b60e7425341fd96d22c6404b811b03e504ee34482c88153212c084813b01510206412808083bf0adc15d81de83df212c42c810910b60b6c0f7884e83eb13dc41288290e22148c38286d50dda099c130830e83df18f428641db8dea0f445d98b3b0ba6) (q (ReplayFast.packedGroup 6 0xe420c85a10532091c48f86730df6223434989331681015649089848087009c1d783b11242261442585690bda00540138627000a2124398803f06a2202c1d186950d3e148c47e805b002a212401f8351004e1a7c47e8695060a09e41bb85690bda00141d783b112421cc440583a3109e106c02a88fd1092148c31385a90b56036c54a84cb00ea038c02189de80ab02f402a82e9032e01643d140558c4e0ebc1d1864516b20cf40178247063a0a64339855900a9016e34b822b019201d405e85a901b501563498620808700f41ea403f802a010c01f828500aa009c1d783b110aa0b3c021816b007d015642d805b0f0a0b7c4b3404390aa0dcc013884f002a0e741dd839f0a8e016c3c282df00ee0a2c3ac403f800a00fc00a8849008609e431380930f8a1792021c279007e042400a862710921cc442a8039083202ac4d88247000a19cc3498043007e106442a8109002a189c055800510921cc4123867108c608e401383b1059e1b3403780910131010e42d87fb102e1e1403d403f90aa0dcc013884f002a09e401f839d073e0e842a3805b12421e1416f835e807f09e44258027002a00fc0028054807f00141778b4d183e09e44e48a330736212c00a884916c2180442a8373173e009c1d18473109e00fc42d8c7b00b61fec3c28c5105be2f744ba835f15820eac5248a97062e30c458e85c50aa201744e48a330736009c13c8015007e216c3c2885506e6016c16f835f075630c44258849015a16b44ba8a49158211cc18b8b1d0c022f7463d8b9f05de2d342e28551152e02241d187fb0a6e208c03285690e62213c20d80f500c601ac3378043091501ae42a86270ce6091c0898b5901da0b12031cc51183e2d841d184bd057e2c5c4dc806a80bb25e42b38a2f137201aa02ac8490c721edc2b486270746024c02a88490c4e1edc2b4885506e60e8c1d783b1059e02b422080810e9e010c032809e80ab216c27687070ece06f201fc279109615a42f680150c4e212442a8373004e0e8c1d783b107520b3c3668921015a0da424f803f019e190c02e87030df6190402a803100c611c44028809010e1f0442487310ece01d42ae83e1015e0c72043c75d048a0c3444040638f822124398885500ca0fdc3af8783048a1e4c0a2876700ea0bf42fc806307c2021a067c03f002a212442a82cf004e09e41b980ad10961cc41d18055097902be280853c810f1ba41a640758c4e2124398876500ea22ea02ac85500aa19b412286d080ab15a442a804300ca027a021c8490e621e5c021883c807f212442a837304f20b3c0568027075e0ec449086cd0752212c00a86270e620e8c427841b0f621ed4057864300ba19042d580870aae091c33980cf005e0a6c347803f00aa064c48840cf8c820ea41d788490e620e8c32288750682015454a88fd0406010a057c0151092189c3988855123e0e4c08c8b5910ea144a056c5230af5024e39884e2804f154c00a80930f42009c2d6884f030609b2013c0150126202c4248731109617b42b48027017a09e4056884f14ea212c2b485ed06a2202c10588fd015e032205ec84909ee13fc2e08265090902be0c0873d04d9024e2a982791092005442585ed0ad202b4049885b0b5a1fec253805b06f21cf435986b105be14dc3af82c111fa0d7441388230f221e4c14682310a8213fc0028484812721541bb82cf109e024c13c884b015a15a405783f7048a1b42057c855059e0ddc0328634815b106c45040ab84f214ea03bc0770de5029e39486370799027e3c6875e8133212429184190072042400a86270e5209f43218a950132273c0e489b1048e1cd435588a30a0220241228adb0ce6241415840999092148c20c81090c4e1ca413e8a951362091c39a85010ce62824348868f007d02463a0884b083200e408486271362091c34e867305f21422047c59d013d01f61228927053901be20c80390212001400a86270e521e1442d827d11da091c39a829b139e19cc3478adb0d220914424866d0a4600fc504807d0a021a7454a40638606262a02ac8490a46213c31387290f6a1ec441e803f04022822021c84905ae0b5427f8484807f21242fc883d06061e3a01dc38114a900c633988eb0ced005642c8015109e086c08a88c28053087c21d401590b200a4214806f002a1fec018882b04d226140558279022604641d58089007e02f2018c06f10b200c442480290852199401d811704d100fe122869a807716b4291803e8063216442580290852168200ac02910b2215c1cb884f01de120c214803b022604641f18031080a00543a6403b885215cc144828b0e99005600a83c713f100c642c811910ae213c144874c805301bc5608859176630c4177803118a200a4415882317ba26141bb827913921494045808908e6100c5248857183e29443fd873d0c02095c2dd803b10aa2e7c2aa84df05862d841b38231008600a4037882b10b200ec42a8205109d010e63d800515522c740218b4d065617145bb8b2103c620f457a89df146609144e7404390ae1cf409886510c8e12f201dc859005201bc41589c908e600c442489850a4a292452882570b76022c044840310ae180439e8c1f17ba208c4138c5105de30c45608bb3006a0c140a58b61169a00ec63d85991552203458e806305de00c4014806f105621644c2808b0112100c1828b4d1582) (ReplayFast.packedGroup 6 0x1ae42b806b04261b7c145839f0742248410b841101be0834016813d07fe0524426406b891a0434035885b10ae085441580a30b6e16d42e8846d10aa096438885bd1091085642b841101be0f641ed421390ae11bc37941399096021409c403b8076215204cc14f0131083e5c886391355082e238845f09aa098c2a441f783ee213207ec85508ca06dc07e82fa840b0ddc18d827b005e03aa0fbc1f710b1080e1b98654840307f442d885503d20d8c17d40c981922152063c6ad018d07f642a845f058e0bea0fcc8570e7a22120fbc3a7109d07d63ba8755030602ee579813e814b0dfc3b480bb014904e631d8138826f21342938523026d07be0f7885883e330c41a184c50d2d07be42683a7109d07b61d1875c83d7216c39e84dd06e60a443ba860d076d0556554815483d311b443b87ba83cb0b0c4b4405384be014a094c855047a182a079c31d0f72171a015c28b023200aa02ec85506e60172035c98101e601aa002c129000a21420f1c23705cd04be22d812e83bb2c040ee41df807e21b456841d988ea07620eec79b0e41076641f8b3303b1076e0a7811e83b32a6404081d8830f061c391845083b3064403d8450823f25745d9811e83af04a44288005109907565808721037d033e0678bba825304a442641c78ede1d8208fc163035602665d98b9d10aa251c04c811f0dc506f6300819082c72e743bd895d01df2e7442a8947013203bc2ed412990b20e9c42740a18a521b4c050404d939228cc57a804d13922124582812902c5045e5ce811682eb2d84596817483531dec0c28051107e02442188087032206a454c4193810e30c40e4413b823602fc0de813a828f06145dd894700a2169c59980ad814e064c0568c3107d2051a067c1bf03be0442056c0ad019d064e59188430122114404381910326071c4ab40cf8122064406741d1825617920e6ca1103932a640c84117928e026408b8468838f180461041bd8236025c0f54177976615540ba872102ed016e42780e503aa016c0c181a281ab045c5ce80d4835328444a38099022e06a20bacb6102ea05dc3c4895c83432d8458081a0836b0bcc5cf41af8a221ef20b9c17311ea027a06ac1af03ca0352088cb61022106be5ce88550b4e2ce406acb6101a906a628887bd177506863cd878902d906662aa8172806f183c0eb803680270eb439d8b57079100360068012832f213423987ac8327312c5bc419198922de20c7cc250f91062e5ab85ca81033144040409198a202420c3cc510dad027e2f3809e830b154404f4177967620c20bac5e7106105ce2f3883282db0e242f7416b84d22162097c12f10b504c6098885a802b18fc00a41638c3a21320aec01703f102f624380bc82ab2c7421080bc811f2d84047415189c20a02047c08f01e9014e138838f00a62e020a7cbb30aaa251a0a6c85b102e1cf43fc869909f1052e5d9855512bd051e3008856828b1554294414391160bec57382f6827f0064427802111de224c5714029885600a2098c5b70d661dda097c39d0899048e42a82c308da1dc40d08336823f2eec04b81be81b731143d580da822f2a041a2833f024618ca08acb61163a29b40aa812312fd044e42c885b03f6062c39f4111829e2e9a081c7150dfd03d65b0814707dd03b630080aa81b702bc4ab40d58b4e1f9c1a289450f55018642a806106660bf2064c241134502a64938ad8813b0ddc428808d06c221440468185026d018e42c840904dd005629088b4800f2eec3df81be800b001c00a80db0d2a001442d882b02990016002885710b22984427400781b6001442b8015000e2164031839d0f49001e04e884b10aa036c0028857002a1ca43138859021210440648849093e035441586ad0b5a16f439c86bd070a109421587a90e1e1a0c00380a910b1001e2f1851700ca001c161813e81ab001442b885510b2151c42740c984fa18dc0e4409d90b2027442485ed01da16b406d882b019200144f38856813b0054076881701b6212429185ad0d5a20ac42a800510ae0dcc3138041109e02744388675025e140418482c301a9027600a800501b603b404e88490a461ab441583b90e1e0d9431b80410c4e1cac42a83730012205c2d688570b2e0c643f980f5138a0b3c28080d5061103d635683650c521394126409d8d5a215441588570b5a07b4121838110b2018c2078279013a018417a40ef977604440df40ed800a215c42a88590a8e213a06dc01510b2036c002885701da16b440b86990ffe1aec25340ed800a215c42d8a7481b7001442c884f0426215a06ac065066a142a067c08708a1029e61280a68193045408b8460817b2d8441087890b8902be5e8848e815b164442040ab8f662102053c7b3187502865e08bd6813f2efc41a4099977e2f5a049c7ed0ff9002e00587f6812331ec423408798f61f8a040cc7d108d01ee63e87e280ef20ac42d4075917203b2009c0130d4d01be20780a080531204014406b8d8e215a031c39d0db10176368885480b7071c4274055882e083a021c17502ed00fe37c815a800b001442c40278aa220ca002c03f002a009c0218005006a212c1854043873a216c2d68a12800b00fc00a800510b616b45094005804e0ebc1d88055004e0e8c01f880b0086152c4de8015000a212439885230642016c2dc80a703ea0aa202dc6950a960424313880b06ee)))) (q (q (ReplayFast.packedGroup 6 0xa6c07b831b0092034c0dc401f88de173200ac321002a11bc4274015802a216c00f83b10aa5007e1bb801f0066152c00a885b008a08340848041006e087442789150052060423f83a3075e1914542890f08ba04fc490802d00560cdc4b9848d010a106409e813509d6297a01bc045002a216c01b8a8500822124291820d02121cbc4278915005211fc28683af0c8a2484016810712e61344042890900e6074c0d2863b0279010620b8786806f005442d8181109d00ce42a801514d2213a010c08b0055007e00a81090226215a00ac00510560104427801f10aa1a840198471006e0054002882b109e007c42a86a1006611c401b802101b212cc206821510910086415884f003e2154350803308e200dc56a813f064208344248539042a0ddc0d68046802b215c035802101462a1c3358001025a16dc28188fd002a2122019c01f10aa1a844278041074e20ac02280550e7a152c3fc804f000a11bc190820d01be104453086130de6079c1ba819b0065013e02c80e101b2297c4248037009e14e4246404f8a4621543fc873d0eb61e4c20c86a11056213c56a8005041a013c09f800302be22ec02b894f0b061ed43868009111e241a02cc005041a016444f8849042e06ca02cc5d50496060c1ba4055803e2154427846f0082215c309812d0a72212201bc1830302178a019c183054d007e022806506e600dc00f846500fd007e00f803302be213c106806500aa00a4190805b00ce0164212805f0255016608483fe803f00dc00f8045109e00140208849041a01942e188570e7a01541b980590c9a03f426b82ff048a026c2da85b709e602941b9800500ca083432684d705fe09140a18471064211bc0698a5f0636106c06288a0814b06e405280e704a502960148005041a04240dd821503a618e409c409b806e01141b98005003e213c032820d00b2193426b82ff0286010423785c310ae1cf402a8029064220ac0f481cb01760cdc11a80cb06360e2c069810515ad01fe19882fa80cf057c106840b0c76017e44c8a450931016e00e801b0149016600f80451056213c002804110921cbc01b820d00ca170c42b873d00aa0dcc0148321074e04240c180f7004a18dc02c884f000a227c0c18523041a01942e18857105604244378331065a135c06c80e5036211c402f842502562264112805b00e2026a02fc0e501b20cb4198810910761a9407f85570271016617f82fb1462080412280c5018611940e58329064a0e2c0e181c5010a05641fe876b0ec100de4278005109200a419083a700b214e402a837300ca118c0128419006e0bcc44540598a72123202bc20d0212193c3ec404190560114045802b109225bc2918057000a0834427818108fe04fc02c8041091a2d1c10a40579092017c06c8849011600ac022884f074e015c012819f033a14e4101885480af037c42b80d905162124045802b067a083424d8057091a14e4479885480bf213c10a853911e6215202cc85506e601fa02bc84f1056001419b804f017604fc23881a30a2a1dd2022c005041a0b7c1ab835905b60b0c42d88551056126c42783a7008a00ac4248523083a1234012821501b2013c19b847103e9011616d885b109e0b0c42a83e301a6212429c8214803f007c4274041823a27a44d6401f874e007c0c0885b008a010442b800501be181c42a801f0302216c415818305520ad42958220808b00944244041803e06040c18378803f0c8400f4021800a083442b806b01be104430981e700b21c9200fc01f0042042402085b1008a015c02f800500aa0dcc032801f00420414106814d01660b3c564845f0a1e06340e7802d011602c407c896c80bf00141068373059e01fc02f808901160d2a02fc03306e6180a02bc0df01b20384313801f00421ca40848855029a152c05980b508e2201c0c6808b020e0a1c01584d110920cdc291848d05461d3c2b883930d0220f40f64045803e0084002820d00be28f442a80b30aa6007c01088550a961a540338005041a017c0ae810900ae189c39483a3075e248402286e5024204240838849042a0a8c20c83fe8243063442481c1042a18dc0908419117612bc123817f0a350106313885b06f21ab402085b50b6e140c4e6860d08c502d642a854b0d2a037c06980d901c2189c394820d02120fdc20d839307fa091c21683a3075e1d6c4908797008a12bc0018229066e18dc24640b38d3e20ac020847c80cf0014084801f0042015c3138729041a11c442281b30fa606340338855067a041c14386950a96200c40384d11092148c24f82150c6e1c44151874f024218bc2b883930d0220f427484af07461d742fc855b141214044e6405f90b621140f140578c0e1cfc0db4021841a042442b806b01be1044431813d114200b4109401f800a08340848019003e00844c78a87009e0384069885708e2078c22f845708a621542a583f700be0a2c02b874480bf0ff442b81e3075e248402f820d04f20ddc01c80b1016a02cc0e840458072011210bc40d0429070623881e308e21e7422f88550a9600d40e0813283c7216c41580c6838310b4142810901c20e4c1fb40578112015c16882e7036f053442a40c7818e216a0c6c005041a216c0c68a1b0c8a078a0c6c85b00b20ba4044818d036e07042244215807212340eb820d08320e9c084813d10c6263c0c0802510b5) (q (ReplayFast.packedGroup 6 0x15540028373173e213c1d38851000e000c2da8031002a28cc4d98a81077a0f940058ac1163a121c41585bf152e212c30080c71766006c579848303d630c431c8b4d0a9e171422381710b9e24d44bf877b029e11d441f809108a2021c0c88a99029606bc37e8a490869006e42b8471000e001442783a710a220ac01880c70c02005442a8c1f173e28cc4d98a81077a0f945608b1d0b7e2a5c0118327012e163449a897f1392292457a86fd03162b440a7801a804721541b9872f109e0e9c4288007000616d40c1803700761374267854f0c1e008c571403b800e1cf4238801310aa0dcc3978003030600c442783a710a200dc27c8045000e213c42a846b08ca0b0c03283730006060c014846f0642000426c860d06360bfc03c854f00760cb40b383f10c1e034448181010ca603ec14f40458a06133c2a7860f0046188a012c2fb05ee0cc4197832d048a13cc2bc8639099e038c01e81270636275c19b89d30ca618b414d82bd0979006e5cf8bb310aa155400a8a331366001454083bd07ca213c1d38ac1163a002c24385bf152e0c9c2c6893512fe10dc2e784751372007400d80b7012e0b0c0188a491392011a011c073043a2422009c85505860dcc42783a710a2001c00185b50b6e060c018833d00421c5428184dd002611c4232846b09f2136430682ff04fe153c19684091132188a009c85500ca183417b4003800e001442783a710a220ac018846f0642000c35083750bc6215c23880d700260e8c42b84a68027199c424853900922d4c05d840f009e004401080528007213c003800310aa0b0c002806506e60e9c428882b002a212c01b8557005211bc10880c91342028c094895b06620cb40b3861316b2008419b860f01ba03940ab81b1041204aa001c8570e7a00c4002884f074e21442b28bb310aa15545cf80071056005442580370aae28cc4d98a81077a0f940058ac1163a121c2df8a970006008c191890f0b1a24d44bf84370b9e16fc5608a81002a28cc425858d126a25fc0be88570c02214460f8565176621542aa82c300ca0dcc5cf803708de21244e48025008a1bd4524833513720494111818b162e077c009814f037e11d40a58bbb01560244228808703222a640538c31015e1eac07a825b09b5000e42b8601000a213c1d38851002a212c60f80310aca2ecc42a8555058601941b98b9f006e001c51989b315020ef41f2800b15822c7424385bf152e21244e4839b149224d44bf84370b9e0114199832f09ae26e452b8171016e000c19d801303161e6c0df8099029611d405580470122120c0c9845080a7081419b404f881e0ddc06b846f07c61d3437980cc8093214429c8024808f2ecc0028a81002606fc0a58bbb015602b404880af08a21eac04380f5032210b454c80531861011642b88550586214441582ff05f608045188245114a277c38186b50d6e1db447e83d70bbe03cc2c7858b0c3100c6003884f074e2144415846f006e00544258a6108fe060442b80450aae185c39e8049002a212c002884f074e214401a8007006e0c84237882b008a05e453088570ff21a840c0855705b600a437f8817109214e41bb8aeb1392011c1d783b1087219145ac892100421f2c017806306da07cc26883a501d601bc3e382450ed61d9414a82b30061011e5d9884f08fe00140c0813f1096155c30b8a57146626cc54083bd07ca2b0458e8851006a2d845a68a6d0b7e2a5c1cd893512fe25743cd800b017a027c5248af515d6215c3008c1f165222840b48b9d023e106c20481bf08ea0a940608bbb12162ccc055804711fe23f461888b3153203c40c886fd030e28fc06d404990aa0dcc032834b03fa008426b4047969a2d845608a33073624d44bf895d037e2eec60f88571096177c4dc808f0f5602bc0538191030e31144ab818f03e212242c28a5c808b213c5308007074e21444158037002a212c3f085b70fbe16d454a837710921cbc2de80450a721c343898851006a16d43ef85b7109e11fc0c0813f10ae05e4004850311fa2bbc267888f007a12f429989e5120209142ee81e10529011616d846f10aa01741a58245067a27da003c85b109e11fc0228047009209e442d8005076a0ebc1d88b7f07220e2c1d18015109611ec53a8a81146626cc1de8aa910921cbc5d98c3115d600dc0c0801f12262a1401081190f9621545ce806309a222644328a450c2e13ec1048073152e27740a08071000e08942a2853c808b216c5758279008e213c0c0801f08fe00a41f98011011604645bf836d00c60c7c5894007800a216c0c4803516c22d342df81ef15822a04223893512fe257458e84130b8a05d442b8601183e09e402281150726251c152800703b10126023885b031200544258049009e011c42d812f109d013e42b88490c72013c42a86a30c2a0e544718426809f29a4427404990b601240c0884e80930054425885b0312012401a8637008e07ec42b87b7109e11fc48a850d08ba21241d1820b02a60a4a024c85514d2213a023c2db10b5011621589b3000a2a041de800b10b607bc5608b1d017a173c2df8aeb169a2d843e584471392052449a8a4914b625fc08a8af512ba251c58280cf03b10106281885a806f213c01b8523109100de428817b026e2122019c2d9033500b63fc8102802b0054086884e802b0054426402b88c6123420c80390472) (ReplayFast.packedGroup 6 0x10e3b6804e805f0e7c2534021909e00ac0258017019e1d3419e803d00422b5402480708043213c0158017019e1d34424802101ae24842378b59021e1d141d380150086033c00b81d7109e00ac19e8183008204fc029833716a600bc1e54043808600b2024c01f015500f642780cf01ae248403b402d91fa033c00b804b005600d400480a5002a0cf4021802d015a118418e803d05be17ac2f980490abe1de43b6877f0bf60ddc57682ab05e202a2025c02b0146005a01dc0cb019a01f2015c859109a213c000885701ae0d3a00bc00110b2005c42a8a7e802f032c04b8035139211cc1de808d15822e7c4268a4907ca065c58e8155010200fc042803b0056000442a82cd002e0dcc42c80b7047201d417f402b937200ac427884d124221640448b59011603dc02d8097019203340658035109e075c06783471092213401d8857011a2b044e48473077a29240cb8155173e0f9458e8081007e02145968a9710aa01941b9885900d601cc05282c9029e2d1402680c1041a19340698419016609e401c8a83027a017c025402b909e025c06480cd019600d40678921068e022c07b8849109a00ec42b808d1582272423983bd1492065c0aa8b9f07ca2c74040803f010a2cb454b808910b2215401189b900b601ac03980a50592053c5a2804d018200aa02dc859011221345ac89210db500ee427808b0112216403f86128057016c01580a10076017a05bc097019221645cf8855007e053c039827680c3032c4278a330736020456083a710990146065809703ae03245ce8855152e020405b803f169a009c37a8051022e018206dc0cf05be01b419e863900f60f8a06cc0cb08e60ef45548b1d03ee2b02068c27716b205aa015c84f03ae09e40328373041a280c479802a819f2134427885102f607fc42c40cd8b7e213a065c1d71501025e01a8b6080d7032442b806f16020664039806b029d00d64268859109e000404b884b074e214401a81e510a9025e42c842d0b4101ae04b80b5173e01aa043c08700e503260008bdc803b071c03940198032007402b40998a8619ca043c0990356021a000c84d00022162010c0210e99020e0418592818f062c0d081df006a2e7a05fcac1150204440df82c9023602fc58b89b90a39030e3cd809a80ef001c03b4015800e0052060c0070969014e00380528177001c0a34063800e018a05cc00703e900b6003802c816f001c0d4405f800e017a05ac007029902ce003813080bb001c02e40b1800e05bc42d4043800e010a004c0070011016e003805a80db001c03640af800e13e202cc00700b102b6003828e80ab001c02a404f800e013a024c0070091011e00380468157001c02240a7800e01a2020c007008100f6003803c8077001c01d4037800e00da052c0070061028e0038a168143001c3c0409f800e1df2012c0070049008e0038022803f001c00f409b82e6021202bc84b10c6015a001c0a701da06f400140978142051442a409595021e6c09d816c800f001c42c4091836a2e7203bc0771309023e5d989dd128d005650b8014810f2ecc0a780ee804f061447a802680e7307c50884751862215c60f860100e501e65d98b6102b6076c0c28078810b2e7c42a8555004d02064278a970ded01f649a807c80ff2154166812880fb25fc0fb8ac080f7212c10680d3021501e6028806080e720fc0394061907e0182039c1c9000501860e6800380060184048405780ae212a038c47f0346216a037c1dd034101ae0ea81108007000c228400594922134002820680cf2924426800515020fb2001c087000601ea003c003000d018e107885a805b00b442d40618006020202fc15110b5017625c885a8013002442d405b85d6216a02cc4ef10b501565c8885a80a7111442d404f9292216a024c57510b5011e4f2885a808b26ac42d403d901a216a01dc6b310b500de2db885a80631cf442d40259046216a011c8dd10b5007e2da885a800f216c16d884d000e09e41bb835f0116216c00f884e80370fd41f2884d077a0014540401590b616dc35485e28027216442783a71099002e292809510a1000e42c884f109a000c00582791141000e42681810026002c00182790812105423f82db0d8605a40148233027e0dac0b282190412074c11280b915c5004e0ca884d01d2102420a82790016000c23f82db02d200a41f8836a8017000c1d783b1087e1b32001c84d00032124003884f074e214400185b50b6e2a5400586a10002215c00985030e2a18945054013909e00544258037000e0e9c1908851105600c400185b50b6e2a54397800b0d4214e42de83830e1a1c4c01a8579099e038c447803d10ae002432b84bd0a66203403e89e48003213c1d38851000e000c2da85b7152a20ac00586a10b7a0e0c29c8321006e0054425840f0002213c1d38851000e000c2da85b7152a20ac00586a10b7a0e0c29c8321067a00bc14b824509e500063a680010a3e140c47e8b3c8017000c0c18005109e11bc42a83730586002c23681290c262d4c0108122801721541618373109e0e9c4288007000616d42db8a95030600dc00a884b10ae002c1a4835b00c204fc05d8471048a120c39e84f303f209ac2bc8b8a8017215c42a82c3000a01941b9872f109e0e9c4288007000616d42db8a95030600a42378321006e00544258013004a11c460f885710aa))) (q (ReplayFast.packedGroup 5 0x213c04b81d7019228cc00180b508de000450f8007000a29241d38ac100362c745a68a6d152e024c05e801300c22bd44ae80950136021a000c001001e0044361400780020014001884b00f6118c06286c2800b00ac0678017009600d4003884b00a60014020833d006e007c4c4861500060e8c1bb813300f600244248a5f07c60bc426781a6800f005c0678053000a010431c8848800b001401580170c2a004c00183a300ba0004067802b002e00d430a8013008e1e4c02c87b700aa014c4c28849001618e4031800d000e285c01887650ece01a425d804511d20274426400d863a029c058876b0d0a131c2668098800b212c01c80cf000a01dc004c0cd019e005c015884f0196025c01a80c9074e2b0400d8b1d0782212c51a8a97149200ec59689590dea02d404980bd0006004c1d589c915ea1bf458081a10186021a002c84b0832033406780170056012c42780c9012e032c01a80030746027c05a884b021225641068a3517662a5c04983a71582006c58e80bd002600641cc864f0a3627743b789c907360204596817500e6023c03786610df9000e01a80cb019a213c0158017019e025c0eb80c90002001413c8003001a2abc519884b169a0e9c560801b163a29b454b8093017a004c4e480b500c205dc524895d15ea0022001c84f0196033c0668097002e075c01a80c90056001413c88a108362abc519884b152e024c1d38ac100362c7405e8849169a004c60f8b9d139202d4052806117660a94524895d017e00fc0b18af501762eec0138a11092e03540014009812a053c039842901a10016424884f005600d402580c9002e033c06580b5005200140338a491766014c30a8013014a017413c83a71582002400a8025004601dc55788a10016212c51989c90836102420a805500c618e4554839b15ea03640b080af063a02f40408175003a02c44a385a50dfa031a00ac84f005600d400b80cb019e025c05a800514922ecc3008279074e2b040098c1f00362c7405e89c9032e0204596801500c6212c51a89590e022bd437e8c3100d6014200ac84f002e00ac02580cf014a014c06d846f04f202e4036833d0c72212c03d8419063608cc02b4013909e00ac00b80cf08de0084017803311820e7c1d086f3040a24843a2833d00262134029884916b200f40208015005900ce427802b002e033c025802f004211bc42680d70e8a029401988490e9a00f419e80150092014c0208043013d0126427802108de213406b87450066103c102402f80f6213c010846f0e8a043c1cf803280432134010802e8087033c01580a511fa012431c8751008501260678017009600ac31c85630bf5) (q (ReplayFast.packedGroup 1 0x2a5c00d8093163a02f405a860108de00145a68a490002287c61889c9032e001c040846300f203140488b9d01060c6a003c0350196033406780170056) (ReplayFast.packedGroup 0 0x216442680cd0056213c00b80cf0196032401a81d70026307c1d38ac10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000008000004040001000000004000000088020000020000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000008000004040001000000004000000088020000020000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000008000004040001000000004000000088020000020000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 77, 87, 91, 122, 156, 174, 182, 207, 231, 234] 0x48000008000004040001000000004000000088020000020000060000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
